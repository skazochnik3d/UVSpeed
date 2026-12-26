"""UVSpeed (formerly ViewFlow): Maya 2027 UV Shell marquee, GPU UV navigation, input coalescing, UV Toolkit shell counts and selection key, index-preserving nudge.

2.1: packed raw-array cache check, zero-copy float32/int32
views, precomputed float64 edge deltas and one batched shell SAT pass for
the UV marquee.
Set optionVar viewFlowDisableMarqueeShellBounds=1 to restore the 2.0 ShellIndex
algorithm without touching the rest of the plugin.

2.2.2: ShellShifter's pins and group squares are drawn in the same frame as the UVs;
faces hidden in the UV editor are neither drawn nor picked by the marquee.
2.2.3: the tile outline of Packing is drawn in that frame too.
2.3.0: new versions are offered from GitHub releases.
2.3.1: the check no longer depends on the GitHub API request limit.
2.4.0: a click in the UV Editor goes straight to Maya and only the marquee rectangle is drawn here;
shell counts are cached for faces too; marquee and GPU data are rebuilt faster after UV edits.
optionVars that restore 2.3.1: viewFlowMarqueeGateAtPress=0, viewFlowDisableMarqueePrecheck=1,
viewFlowDisableShellStatsPolygon=1, viewFlowDisableMarqueeRebind=1, viewFlowDisableGPUArrayPack=1,
viewWNormalizeSelection=0 (the faster first Move of one large shell).
Off by default: viewFlowDiagnostics=1 writes UVSpeed-diagnostics.jsonl to the temporary folder.
2.6.0: UVSpeed menu > GPU Move (W + MMB), viewWGPUDrag=1.
2.8.4: no Q picks from an index that is being rebuilt, the index returns after an error by itself,
an update never replaces a newer version and Maya sessions install one at a time.
2.8.3: the smooth preview cap is gone; scenes keep their own smoothing.
2.8.0: color-managed texture and UV display settings during GPU W.
2.7.0: shared multi-mesh UV snapshot for plain Q clicks and GPU W.
2.6.1: drag the W centre or U/V arrows with LMB in the same preview mode.
2.5.0: exact layout snapshots shared by Move and Toolkit, public Maya API bulk reads.
viewFlowDisableIndexCache=1 restores 2.4 reads and invalidation.
viewFlowDisableStatsReuse=1 disables count reuse across UV edits only.

"""
import copy
import gc
import hashlib
import json
import math
import os
import re
import struct
import sys
import tempfile
import threading
from time import perf_counter, strftime

from maya import cmds, utils
from maya.api import OpenMaya as om
from PySide6.QtGui import QCursor, QImage, QMouseEvent, QPainter, QPen, QRegion
from PySide6.QtCore import QRectF, QPoint, QPointF, QEvent, QObject, Qt, QTimer
from PySide6.QtWidgets import QWidget, QApplication, QMessageBox
import shiboken6

VERSION = '2.8.4'  # The release workflow and the updater look for this exact line.


def maya_useNewAPI():
    pass


_instance = None
_exit_callback = None
E = QEvent.Type
B = Qt.MouseButton
K = Qt.KeyboardModifier


def option(name, default=0):
    return cmds.optionVar(q=name) if cmds.optionVar(exists=name) else default


def int_array(values):
    """MIntArray as a read-only NumPy array. np.asarray converts it element by element, 1.5 times slower."""
    import numpy as np
    return np.frombuffer(struct.pack('<%di' % len(values), *values), np.int32)


def uv_edges(ids, nxt, labels, np):
    """Every undirected UV edge once as a pair of UV ids, sorted by shell, and whether it is a UV border."""
    keys = np.minimum(ids, nxt).astype(np.uint64) << np.uint64(32)
    keys |= np.maximum(ids, nxt).astype(np.uint64)
    keys.sort()
    keep = np.r_[True, keys[1:] != keys[:-1]]
    border = np.diff(np.r_[np.flatnonzero(keep), len(keys)]) == 1
    keys = keys[keep]
    pairs = np.column_stack((keys >> np.uint64(32), keys & np.uint64(0xffffffff))).astype(np.int32)
    order = np.argsort(labels[pairs[:,0]], kind='stable')
    return pairs[order], border[order]


def shell_starts(labels, size, np):
    """First row of every shell, and the end, in rows that are sorted by shell."""
    return np.searchsorted(labels, np.arange(size+1))


def split_shells(rows, start, chosen, np):
    """(rows of the chosen shells, all others) as lists of slices: a drag copies, it does not search."""
    cuts = start[np.flatnonzero(np.diff(np.r_[False, chosen, False].astype(np.int8)))].tolist()
    inside = [rows[i:j] for i, j in zip(cuts[::2], cuts[1::2])]
    return inside, [rows[i:j] for i, j in zip([0]+cuts[1::2], cuts[::2]+[len(rows)])]


def uv_points(mesh, np):
    """UV coordinates of the current set as an (n, 2) float array."""
    return np.column_stack([np.frombuffer(struct.pack('<%df' % len(a), *a), '<f4') for a in mesh.getUVs()])


def diagnose(kind, **data):
    """One line per finished action, never per mouse move."""
    if not option('viewFlowDiagnostics'):
        return
    try:
        with open(os.path.join(tempfile.gettempdir(), 'UVSpeed-diagnostics.jsonl'), 'a', encoding='utf-8') as file:
            file.write(json.dumps({'time': strftime('%H:%M:%S'), 'kind': kind, **data}) + '\n')
    except OSError:
        pass


class NudgeGate(om.MPxCommand):
    """Read-only gate. Maya executes the actual edit and owns Undo/Redo."""
    name = 'viewFlowCanNudge'
    last_report = None

    @staticmethod
    def eligible():
        return NudgeGate.reason() is None

    @staticmethod
    def reason():
        """None when the fast path is safe, otherwise why Maya keeps polyEditUV."""
        if not cmds.undoInfo(q=True, state=True):
            return 'Undo is off'
        if not cmds.selectType(q=True, meshUVShell=True):
            return 'not in UV Shell selection mode'
        if cmds.softSelect(q=True, softSelectEnabled=True):
            return 'Soft Selection is on'
        if cmds.symmetricModelling(q=True, symmetry=True):
            return 'symmetry is on'
        sel = om.MGlobal.getActiveSelectionList()
        if sel.length() != 1:
            return 'selection is not one object'
        path, comp = sel.getComponent(0)
        if (comp.apiType() != om.MFn.kMeshMapComponent or path.isInstanced()
                or not path.node().hasFn(om.MFn.kMesh)):
            return 'not UVs of one non-instanced mesh'
        part = om.MFnSingleIndexedComponent(comp)
        if part.isComplete or part.hasWeights:
            return 'whole-mesh or weighted UV selection'
        if part.elementCount < 8000:
            return 'small selection (%d UVs)' % part.elementCount
        fn = om.MFnMesh(path)
        shape = path.fullPathName()
        if fn.isFromReferencedFile or fn.isLocked or fn.isIntermediateObject:
            return 'mesh is referenced, locked or intermediate'
        if len(fn.getUVSetNames()) != 1 or fn.currentUVSetName() != 'map1':
            return 'mesh needs exactly one UV set named map1'
        if (cmds.listConnections(shape + '.inMesh', s=True, d=False)
                or cmds.listConnections(shape + '.uvSet', s=True, d=False)):
            return 'mesh has construction history'
        if cmds.getAttr(shape + '.uvSet[0].uvSetPoints', lock=True):
            return 'UV points are locked'
        # Avoid construction history and other attached graph consumers.
        inputs = cmds.listConnections(shape, source=True, destination=False)
        if inputs:
            return 'shape has input connections (%s)' % ', '.join(sorted(set(inputs))[:3])
        outputs = cmds.listConnections(shape, source=False, destination=True) or []
        other = sorted({node for node in outputs if cmds.nodeType(node) != 'shadingEngine'})
        if other:
            return 'shape feeds non-shading nodes (%s)' % ', '.join(other[:3])
        # Keep the native path on already compact selections.
        indices = part.getElements()
        breaks = 0
        last = -1
        for i in indices:
            if i != last + 1:
                breaks += 1
                if breaks >= 2000:
                    break
            last = i
        if breaks < 2000:
            return 'selection is compact (%d index gaps)' % breaks
        free = cmds.polyPinUV(shape + '.map[*]', q=True, unpinned=True)
        if not (free and len(free) == 1 and free[0].endswith('.map[0:%d]' % (fn.numUVs()-1))):
            return 'mesh has pinned UVs'
        return None

    def doIt(self, args):
        try:
            why = self.reason()
        except Exception as exc:
            why = 'check failed: %s' % exc
        ok = why is None
        # One line per change, so repeated arrow presses do not flood the Script Editor.
        report = 'fast polyMoveUV' if ok else 'native polyEditUV, ' + why
        if report != NudgeGate.last_report:
            NudgeGate.last_report = report
            om.MGlobal.displayInfo('UVSpeed nudge: ' + report)
        self.clearResult()
        self.setResult([int(ok)])


class ToolkitMove:
    """Only replace the final relative translation in the known Maya 2027 script."""
    digest = '4cc28fc88a9213e109ab581107e8f628c1b57fa3bf1cc7d84d737b2c10df5acc'
    original = None
    marker = None

    def replaced_by_maya(self):
        # The toolkit can source the original procedure again during startup.
        from maya import mel
        return bool(self.original and mel.eval('whatIs "performPolyNudgeUVs"') != self.marker)

    def install(self):
        import os, hashlib
        from pathlib import Path
        from maya import mel
        path = Path(os.environ['MAYA_LOCATION']) / 'scripts/others/performPolyNudgeUVs.mel'
        source = mel.eval('whatIs "performPolyNudgeUVs"')
        self.original = None
        if not source.replace('\\', '/').lower().endswith(path.as_posix().lower()):
            return
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != self.digest:
            return
        script = raw.decode('utf-8').replace('\r\n', '\n')
        script = script[script.index('proc setOptionVars'):]
        old = 'evalEcho ($cmd);'
        if script.count(old) != 1:
            return
        new = """
        if ($snapRelative && `exists "viewFlowCanNudge"`) {
            int $vfAllow[] = `viewFlowCanNudge`;
            if ($vfAllow[0]) {
                $cmd = ("polyMoveUV -ch 0 -tu " + $uValue + " -tv " + $vValue);
            }
        }
        evalEcho ($cmd);
        """
        mel.eval(script.replace(old, new))
        self.marker = mel.eval('whatIs "performPolyNudgeUVs"')
        self.original = path.as_posix()

    def close(self):
        from maya import mel
        if self.original and mel.eval('whatIs "performPolyNudgeUVs"') == self.marker:
            mel.eval('source "' + self.original + '";')
        self.original = None


class UVIndexCache:
    """One immutable snapshot for the last large mesh, shared on Maya's UI thread."""
    def __init__(self):
        self.clear()

    def clear(self):
        self.owner = self.snapshot = self.buffer = None
        self.capacity = 0

    def _bytes(self, array, api):
        # MIntArray.get copies into a caller-owned int[] via the public Maya API.
        # Never borrow storage from a Python wrapper or keep a pointer to the array.
        n = array.length()
        if not n:
            return b''
        if n > self.capacity:
            buf = api.MScriptUtil()
            buf.createFromList([0] * n, n)
            self.buffer, self.capacity = buf, n
        dest = self.buffer.asIntPtr()
        array.get(dest)
        return _ct.string_at(int(dest), 4 * n)

    def read(self, path, mesh):
        """Verify UV assignment AND polygon connectivity, even on a clean node."""
        if (option('viewFlowDisableIndexCache') or path.isInstanced()
                or mesh.numFaceVertices > 4000000 or mesh.numPolygons > 4000000):
            return None
        try:
            from maya import OpenMaya as api
            selection = api.MSelectionList()
            name = path.fullPathName()
            selection.add(name)
            legacy_path = api.MDagPath()
            selection.getDagPath(0, legacy_path)
            if selection.length() != 1 or legacy_path.fullPathName() != name:
                return None
            source = api.MFnMesh(legacy_path)
            uvset = mesh.currentUVSetName()
            if source.currentUVSetName() != uvset:
                return None
            counts, ids = api.MIntArray(), api.MIntArray()
            source.getAssignedUVs(counts, ids)
            indices = self._bytes(ids, api)
            faces = self._bytes(counts, api)
            source.getVertices(counts, ids)
            layout = (faces, indices, self._bytes(counts, api), self._bytes(ids, api),
                      uvset, mesh.numUVs(), mesh.numVertices)
            node = path.node()
            if (self.owner is not None and self.owner.isValid()
                    and self.owner.object() == node and layout == self.snapshot):
                return self.snapshot
            self.owner = om.MObjectHandle(node)
            self.snapshot = layout
            return layout
        except Exception:
            self.clear()
            return None


class ShellStats:
    """Memoize UV Toolkit's count for one mesh, with exact component equality."""
    proc = 'uvTkUpdateSelectionCompInfo'
    digest = '2f9b7d3a816387e45d645d5f29747725b1ecd7e973515bc1d29b86ee3784ccae'
    limit = 4000000

    def __init__(self, cache=None):
        self.cache = cache
        self.layout = None
        self.pending = False
        self.entries = []
        self.handle = self.callback = self.original = None
        self.checked = False
        self.hits = self.misses = 0

    def install(self):
        if self.checked:
            return
        from maya import mel
        import hashlib, os
        from pathlib import Path
        path = Path(os.environ['MAYA_LOCATION']) / 'scripts/others/uvTkBuildSelectionOptions.mel'
        source = mel.eval('whatIs "' + self.proc + '"')
        if not source.endswith(path.name) and source != getattr(mel, '_viewFlowRestored', None):
            return
        self.checked = True
        try:
            if source.endswith(path.name) and not source.replace('\\', '/').lower().endswith(path.as_posix().lower()):
                return
            data = path.read_text(encoding='utf-8')
            body = data[data.index('global proc ' + self.proc + '()'):
                        data.index('global proc uvTkUpdateSelectionStyleInfo()')].strip()
            if hashlib.sha256(body.encode()).hexdigest() != self.digest:
                return
            # Keep the native expression for unsupported selections.
            old = '$numSelItems = size(`polyEvaluate -activeUVShells`);'
            new = ('int $vfCounts[] = `viewFlowShellCount`; '
                   '$numSelItems = $vfCounts[0]; if ($numSelItems < 0) ' + old)
            # The first selCount is only tested against zero. Avoid turning
            # a fragmented UV component into thousands of MEL strings.
            query = 'int $selCount = size(`ls -sl`);'
            probe = ('int $vfProbe[] = `viewFlowShellCount "probe"`; '
                     'int $selCount = $vfProbe[0]; '
                     'if ($selCount < 0) $selCount = size(`ls -sl`);')
            if body.count(old) == 1 and body.count(query) == 1:
                mel.eval(body.replace(old, new).replace(query, probe))
                self.original = body
        except (OSError, ValueError, RuntimeError) as exc:
            om.MGlobal.displayWarning('UVSpeed UV Toolkit: ' + str(exc))

    def dirty(self, node, plug, *_):
        if self.entries and plug.partialName(useLongNames=True, useFullAttributePath=True).split('[')[0] in (
                'uvSet', 'currentUVSet', 'inMesh', 'outMesh', 'worldMesh', 'cachedInMesh'):
            if self.layout is not None:
                self.pending = True
            else:
                self.entries.clear()

    def clear(self):
        self.layout = None
        self.pending = False
        self.entries.clear()
        if self.callback is not None:
            try:
                om.MMessage.removeCallback(self.callback)
            except RuntimeError:
                pass
            self.callback = self.handle = None

    def close(self):
        self.clear()
        if self.original:
            from maya import mel
            mel.eval(self.original)
            mel._viewFlowRestored = mel.eval('whatIs "' + self.proc + '"')
            self.original = None

    def count(self, probe=False):
        selection = om.MGlobal.getActiveSelectionList()
        if selection.length() != 1:
            return -1
        path, obj = selection.getComponent(0)
        kind = obj.apiType()  # A shell picked in Maya 2027 is a face component.
        if (kind != om.MFn.kMeshMapComponent and
                (kind != om.MFn.kMeshPolygonComponent or option('viewFlowDisableShellStatsPolygon'))
                or not path.node().hasFn(om.MFn.kMesh) or path.isInstanced()):
            return -1
        comp = om.MFnSingleIndexedComponent(obj)
        size = comp.elementCount
        if comp.isComplete or size < 1 or size > self.limit:
            return -1
        if probe:
            return 1
        node = path.node()
        if self.handle is None or not self.handle.isValid() or self.handle.object() != node:
            self.clear()
            self.callback = om.MNodeMessage.addNodeDirtyPlugCallback(node, self.dirty)
            self.handle = om.MObjectHandle(node)
        mesh = om.MFnMesh(path)
        reuse = (self.cache is not None and size >= 5000 and
                 not option('viewFlowDisableStatsReuse') and not option('viewFlowDisableIndexCache'))
        if self.pending or (reuse and self.layout is None):
            # A coordinate-only edit preserves counts. Discard every cached count
            # when a seam, UV assignment, set or polygon changed, even at equal size.
            layout = self.cache.read(path, mesh) if reuse else None
            if layout is None or layout is not self.layout:
                self.entries.clear()
            self.layout, self.pending = layout, False
        signature = (kind, mesh.currentUVSetName(), mesh.numUVs(), mesh.numPolygons, mesh.numFaceVertices, size)
        for i, (key, saved, total) in enumerate(self.entries):
            if signature == key and comp.isEqual(saved):
                self.entries.insert(0, self.entries.pop(i))
                self.hits += 1
                return total
        self.misses += 1
        clock = perf_counter()
        total = len(cmds.polyEvaluate(activeUVShells=True) or [])
        diagnose('shell count', component=obj.apiTypeStr, items=size, hits=self.hits, misses=self.misses,
                 count_ms=round((perf_counter() - clock) * 1000, 1))
        # Maya may reuse the live component. Keep a private copy for equality checks.
        snapshot = om.MFnSingleIndexedComponent()
        saved = snapshot.create(kind)
        snapshot.addElements(comp.getElements())
        self.entries.insert(0, (signature, saved, total))
        while len(self.entries) > 32 or sum(e[0][-1] for e in self.entries) > self.limit:
            self.entries.pop()
        return total


class TreeSelectionKey:
    """UV Toolkit joins `ls -sl` with a quadratic MEL loop on every selection change
    (27 s for 52k ranges). Build the identical string in Python instead."""
    proc = 'uvTkUVSetResolveActiveObjs'
    digest = 'aa5537c46f7dca3cb1522e1583231c8f5faada654c98b4a1b094c0ff3bd7c453'
    old = '$sel = stringArrayToString(`ls -sl`, " ");'
    new = '$sel = python("\' \'.join(__import__(\'maya.cmds\').cmds.ls(sl=True) or [])");'
    original = marker = None

    def installed(self):
        from maya import mel
        return bool(self.original and mel.eval('whatIs "' + self.proc + '"') == self.marker)

    def install(self):
        import os, hashlib
        from pathlib import Path
        from maya import mel
        if self.installed():
            return
        self.original = None
        path = Path(os.environ['MAYA_LOCATION']) / 'scripts/others/uvTkBuildUVSetsOptions.mel'
        source = mel.eval('whatIs "' + self.proc + '"')
        # Only patch Autodesk's own file, sourced from the running Maya.
        if not source.replace('\\', '/').lower().endswith(path.as_posix().lower()):
            return
        data = path.read_text(encoding='utf-8')
        body = data[data.index('global proc ' + self.proc + '()'):
                    data.index('global proc uvTkResolveAndUpdateTrees()')].strip()
        if hashlib.sha256(body.encode()).hexdigest() != self.digest or body.count(self.old) != 1:
            return
        # Autodesk immediately sorts the deduplicated selection + hilite list.
        # Sort first and collapse adjacent duplicates in a single pass.
        unique = '$gUVTkUVSetActiveObjs = stringArrayRemoveDuplicates( $gUVTkUVSetActiveObjs );'
        order = '$gUVTkUVSetActiveObjs = sort($gUVTkUVSetActiveObjs);'
        if body.count(unique) == body.count(order) == 1:
            faster = """if (size($gUVTkUVSetActiveObjs) >= 100 &&
                    (!`optionVar -exists viewFlowDisableTreeSort` ||
                     !`optionVar -q viewFlowDisableTreeSort`)) {
                string $vfSorted[] = sort($gUVTkUVSetActiveObjs);
                string $vfUniq[];
                int $vfN = 0;
                for ($vfName in $vfSorted) {
                    if (!$vfN || $vfName != $vfUniq[$vfN-1]) {
                        $vfUniq[$vfN] = $vfName;
                        $vfN++;
                    }
                }
                $gUVTkUVSetActiveObjs = $vfUniq;
            } else { """ + unique + order + " }"
            body = body.replace(order, '').replace(unique, faster)
        mel.eval(body.replace(self.old, self.new))
        self.marker = mel.eval('whatIs "' + self.proc + '"')
        self.original = path.as_posix()

    def close(self):
        from maya import mel
        if self.installed():
            # The file only defines procedures, so sourcing it restores them unchanged.
            mel.eval('source "' + self.original + '";')
        self.original = None


class ShellCountCommand(om.MPxCommand):
    command = 'viewFlowShellCount'

    def doIt(self, args):
        try:
            probe = len(args) == 1 and args.asString(0) == 'probe'
            result = _instance.stats.count(probe) if _instance else -1
        except (TypeError, ValueError, RuntimeError, AttributeError):
            result = -1
        self.clearResult()
        self.setResult([int(result)])


# Private Maya interfaces are enabled only for the two verified binaries.
# No patching. Resolve the live port anew when committing a gesture.
import ctypes as _ct
from PySide6.QtGui import QSurfaceFormat, QVector4D
from PySide6.QtOpenGL import QOpenGLWindow, QOpenGLBuffer, QOpenGLShaderProgram, QOpenGLShader


class UVPort:
    """Camera of the UV Editor. Maya offers no command for it.

    The view object is recognised by its class name, which the compiler stores beside the method
    table. Unlike addresses, it stays the same when an update of Maya 2027 rebuilds the libraries.
    """
    NAME = b'.?AV?$TiiView_generic@TTrgbaPoint32@@@@\0'
    library = None
    table = None
    checked = warned = False

    @classmethod
    def peek(cls, address, layout):
        """Unpack memory of this process, or None if it is not mapped: a wrong guess must not crash Maya."""
        data = _ct.create_string_buffer(struct.calcsize(layout))
        if address and cls.memory(_ct.c_void_p(-1), address, data, len(data), None):
            return struct.unpack(layout, data.raw)

    @classmethod
    def load(cls):
        """Find the two camera functions of ImageUI by name."""
        import os
        if os.name != 'nt' or om.MGlobal.apiVersion() // 10000 != 2027:
            return
        library = _ct.WinDLL(os.path.join(os.environ['MAYA_LOCATION'], 'bin', 'ImageUI.dll'))
        cls.read = getattr(library, '?getView@?$TiiView_generic@TTrgbaPoint32@@@@QEAAXAEAVTdblRect@@@Z')
        cls.write = getattr(library, '?view@?$TiiView_generic@TTrgbaPoint32@@@@QEAAXAEBVTdblRect@@@Z')
        for fn in (cls.read, cls.write):
            fn.argtypes = [_ct.c_void_p, _ct.POINTER(_ct.c_double)]
            fn.restype = None
        cls.memory = _ct.WinDLL('kernel32').ReadProcessMemory
        cls.memory.argtypes = [_ct.c_void_p, _ct.c_void_p, _ct.c_void_p, _ct.c_size_t, _ct.c_void_p]
        cls.library = library

    @classmethod
    def known(cls, table):
        """Is this the method table of the view class itself, inside ImageUI?"""
        base = cls.library._handle
        locator = (cls.peek(table - 8, '<Q') or (0,))[0]  # MSVC x64 type information.
        found = cls.peek(locator, '<6I')
        if not found or found[0] != 1 or found[1] or base + found[5] != locator:
            return False
        return cls.peek(base + found[3] + 16, '<%ds' % len(cls.NAME)) == (cls.NAME,)

    @classmethod
    def find(cls, widget):
        if widget.metaObject().className() != 'QmayaGLWidget':
            return None
        if not cls.checked:
            cls.checked = True
            try:
                cls.load()
            except (AttributeError, OSError):
                pass
            if not cls.library:
                cls.warn()
        if not cls.library:
            return None
        # QmayaGLWidget keeps its view here.
        obj = (cls.peek(shiboken6.getCppPointer(widget)[0] + 0x30, '<Q') or (0,))[0]
        table = (cls.peek(obj, '<Q') or (0,))[0]
        if table and table == cls.table:
            return obj
        if obj and cls.table is None:
            if cls.known(table):
                cls.table = table
                return obj
            cls.warn()

    @classmethod
    def warn(cls):
        if not cls.warned:
            cls.warned = True
            om.MGlobal.displayWarning('UVSpeed: this Maya build is not supported yet, UV Editor acceleration is off.')

    @classmethod
    def bounds(cls, widget):
        port = cls.find(widget)
        if port:
            r = (_ct.c_double * 4)()
            cls.read(port, r)
            if 1e-10 < r[2]-r[0] < 1e9 and 1e-10 < r[3]-r[1] < 1e9:
                return tuple(r)


class ShellLayer:
    """ShellShifter's pins and group squares, painted into UVSpeed's own frame.

    ShellShifter shows them in a separate window placed by Maya's camera, and that
    camera stands still until UVSpeed commits a gesture. While UVSpeed moves the picture
    it paints them itself with the camera on screen and keeps that window invisible.
    """
    PAINT = ('_draw_tiles', '_draw_distortion', '_draw_pins')
    broken = False

    def __init__(self, view, overlay, tile):
        self.view = view
        self.overlay = overlay  # Pins, squares and distortion, or None.
        self.tile = tile  # Outline of the tile picked for Packing, or None.
        self.image = None
        self.taken = []

    @staticmethod
    def find(view):
        for w in QApplication.topLevelWidgets():
            if (w.objectName() == 'uvStraightColorOverlay' and getattr(w, 'viewport', None) == view
                    and not getattr(w, 'closing', True)):
                return w

    @staticmethod
    def find_tile(view):
        for w in QApplication.topLevelWidgets():
            if w.metaObject().className() == 'TileOverlay' and w.parentWidget() == view:
                return w

    @classmethod
    def visible(cls, view):
        """Layer over this view, None without ShellShifter's windows, False when they cannot be drawn here."""
        overlay, tile = cls.find(view), cls.find_tile(view)
        overlay = overlay if overlay is not None and overlay.isVisible() else None
        tile = tile if tile is not None and tile.isVisible() else None
        if overlay is None and tile is None:
            return None
        if (cls.broken or (overlay is not None and not all(callable(getattr(overlay, n, None)) for n in cls.PAINT))
                or (tile is not None and getattr(tile, 'bounds', None) is None)):
            return False
        return cls(view, overlay, tile)

    def widgets(self):
        return [w for w in (self.overlay, self.tile)
                if w is not None and shiboken6.isValid(w) and not getattr(w, 'closing', False)]

    def camera(self):
        """Maya's (left, right, bottom, top)."""
        return self.overlay.bounds_provider() if self.overlay is not None else self.tile.bounds

    def draw_tile(self, painter, bounds):
        # The picker follows Maya's camera; name the tile under the pointer on this picture.
        w, view = self.tile, self.view
        point = view.mapFromGlobal(QCursor.pos())
        if not view.rect().contains(point):
            return
        l, r, b, t = bounds
        w.bounds = bounds
        w.tile = (math.floor(l+point.x()*(r-l)/view.width()), math.floor(t-point.y()*(t-b)/view.height()))
        w.render(painter, QPoint(), QRegion(), QWidget.RenderFlag(0))

    def picture(self, rect):
        """Transparent image for a (left, bottom, right, top) camera, or None."""
        live = self.widgets()
        if ShellLayer.broken or not live:
            return None
        ratio = self.view.devicePixelRatioF()
        size = self.view.size() * ratio
        if self.image is None or self.image.size() != size:
            self.image = QImage(size, QImage.Format_ARGB32_Premultiplied)
            self.image.setDevicePixelRatio(ratio)
        self.image.fill(Qt.transparent)
        l, b, r, t = rect
        painter = QPainter(self.image)
        try:
            painter.setRenderHint(QPainter.Antialiasing)
            if self.overlay in live:
                for name in self.PAINT:
                    painter.setPen(Qt.NoPen)
                    getattr(self.overlay, name)(painter, (l, r, b, t))
            if self.tile in live:
                self.draw_tile(painter, (l, r, b, t))
        except Exception as exc:
            # Another ShellShifter version: later gestures use Maya's own navigation.
            ShellLayer.broken = True
            om.MGlobal.displayWarning('UVSpeed: cannot draw ShellShifter layers: ' + str(exc))
            return None
        finally:
            painter.end()
        return self.image

    def take(self):
        """Hide ShellShifter's windows once the first combined frame is painted."""
        if not self.taken:
            self.taken = self.widgets()
            for w in self.taken:
                w.setWindowOpacity(0.0)
                w.setUpdatesEnabled(False)

    def give_back(self):
        taken, self.taken = self.taken, []
        for w in taken:
            if not shiboken6.isValid(w):
                continue
            w.setUpdatesEnabled(True)
            try:
                if w is self.tile:
                    camera = UVPort.bounds(self.view)
                    if camera:
                        w.bounds = camera[0], camera[2], camera[1], camera[3]
                elif not w.closing:
                    w._sync_projection_after_event()
                    w.moving = False  # Its copy of the viewport would still hold our pins.
            except Exception as exc:
                om.MGlobal.displayWarning('UVSpeed: ShellShifter camera: ' + str(exc))
            if shiboken6.isValid(w):
                w.repaint()
                w.setWindowOpacity(1.0)
        # ShellShifter may have replaced its layer meanwhile.
        overlay = ShellLayer.find(self.view) if shiboken6.isValid(self.view) else None
        if overlay is not None:
            self.view.installEventFilter(overlay)


def isolated(panel, unknown=False):
    """The UV editor shows only the faces of displayFacesWithGroupId."""
    try:
        return (bool(cmds.textureWindow(panel, q=True, useFaceGroup=True))
                if cmds.textureWindow(panel, exists=True) else unknown)
    except RuntimeError:
        return unknown


def shown_faces(path, mesh, np):
    """Per-face mask of an isolated UV editor."""
    shown = np.zeros(mesh.numPolygons, bool)
    wanted = mesh.findPlug('displayFacesWithGroupId', False).asInt()
    groups = mesh.findPlug('instObjGroups', False).elementByLogicalIndex(
        path.instanceNumber()).child(mesh.attribute('objectGroups'))
    for i in range(groups.numElements()):
        group = groups.elementByPhysicalIndex(i)
        if group.child(mesh.attribute('objectGroupId')).asInt() != wanted:
            continue
        data = om.MFnComponentListData(group.child(mesh.attribute('objectGrpCompList')).asMObject())
        for j in range(data.length()):
            obj = data.get(j)
            if obj.hasFn(om.MFn.kMeshPolygonComponent):
                comp = om.MFnSingleIndexedComponent(obj)
                if comp.isComplete:
                    shown[:] = True
                else:
                    shown[np.asarray(comp.getElements(), dtype=np.int64)] = True
    return shown


class UVBuffer(QOpenGLWindow):
    """Static line and point buffers in UV space. Only uniforms change on navigation."""
    def __init__(self, owner):
        super().__init__()
        fmt = QSurfaceFormat()
        fmt.setVersion(2, 1)
        fmt.setSwapInterval(0)
        self.setFormat(fmt)
        self.setFlag(Qt.WindowTransparentForInput)
        self.owner = owner
        self.program = self.buffer = None
        self.uploads = self.draws = 0
        self.generation = -1
        self.failed = False

    def initializeGL(self):
        try:
            p = QOpenGLShaderProgram(self)
            if not p.addShaderFromSourceCode(QOpenGLShader.Vertex, """
                #version 120
                attribute vec3 uv;
                uniform vec4 camera;
                varying vec3 color;
                void main(){
                    gl_Position=vec4((uv.xy-camera.xy)*camera.zw-1.,0.,1.);
                    color=uv.z<0.?vec3(.23):mix(vec3(.72),vec3(0.,1.,0.),uv.z);
                }""") or not p.addShaderFromSourceCode(QOpenGLShader.Fragment, """
                #version 120
                varying vec3 color;
                void main(){gl_FragColor=vec4(color,1.);}""") or not p.link():
                raise RuntimeError(p.log())
            self.program = p
            self.point_size = _ct.WinDLL("opengl32.dll").glPointSize
            self.point_size.argtypes = [_ct.c_float]
            self.point_size.restype = None
            self.buffer = QOpenGLBuffer()
            if not self.buffer.create():
                raise RuntimeError('OpenGL buffer creation failed')
            self.generation = -1
        except Exception as exc:
            self.fail(exc)

    def fail(self, exc):
        self.failed = True
        om.MGlobal.displayWarning('UVSpeed GPU: ' + str(exc))
        QTimer.singleShot(0, self.owner.cancel)

    def paintGL(self):
        if self.failed or not (self.owner.active or self.owner.held):
            return
        try:
            gl = self.context().functions()
            gl.glViewport(0,0,self.width(),self.height())
            gl.glClearColor(.36, .36, .36, 1.)
            gl.glClear(0x4000)
            if not self.program.bind() or not self.buffer.bind():
                raise RuntimeError('OpenGL bind failed')
            if self.generation != self.owner.generation:
                data = self.owner.data
                self.buffer.allocate(data, len(data))
                if self.buffer.size() != len(data):
                    raise RuntimeError('GPU upload failed')
                self.generation = self.owner.generation
                self.uploads += 1
            l,b,r,t = self.owner.rect
            self.program.setUniformValue('camera', QVector4D(l,b,2/(r-l),2/(t-b)))
            self.program.enableAttributeArray('uv')
            self.program.setAttributeBuffer('uv', 0x1406, 0, 3, 12)
            gl.glDrawArrays(1, 0, self.owner.lines)
            self.point_size(4.)
            gl.glDrawArrays(0, self.owner.lines, self.owner.points)
            self.program.disableAttributeArray('uv')
            self.buffer.release()
            self.program.release()
            layer = self.owner.layer
            image = layer.picture(self.owner.rect) if layer else None
            if image is not None:
                painter = QPainter(self)
                painter.drawImage(0, 0, image)
                painter.end()
                layer.take()
            self.draws += 1
        except Exception as exc:
            self.fail(exc)


class GPUView:
    def __init__(self, view, panel):
        self.view = view
        self.panel = panel
        self.isolated = False
        self.layer = None
        self.held = self.active = self.valid = False
        self.generation = 0
        self.data = None
        self.callbacks = []
        self.window = None
        self.job = None
        self.prep = QTimer(view)
        self.prep.setSingleShot(True)
        self.prep.timeout.connect(self.prepare)
        self.prep.start(400)
        self.selection = om.MEventMessage.addEventCallback('SelectionChanged', self.invalidate)

    def invalidate(self, *_):
        # Maya may be evaluating the graph. Do not change Qt visibility in that callback.
        if self.held or self.active:
            QTimer.singleShot(0, self.drop_invalid)
        self.valid = False
        self.job = None
        if shiboken6.isValid(self.prep):
            self.prep.start(400)

    def drop_invalid(self):
        if not self.valid:
            self.cancel()

    def check_camera(self):
        if self.held and (not self.valid or not self.view.isVisible()
                          or UVPort.bounds(self.view) != self.committed
                          or isolated(self.panel) != self.isolated):
            self.cancel()

    def prepare(self):
        # Work on the UI thread in short slices. New selections cancel the iterator.
        try:
            if not self.view.isVisible() or self.active:
                self.prep.start(750)
                return
            if self.job is None:
                self.clear_nodes()
                self.data = None
                selection = om.MGlobal.getActiveSelectionList()
                if selection.length() < UVPreview.MIN_ITEMS:
                    return
                option = UVPreview.DISABLE_OPTION
                if cmds.optionVar(exists=option) and cmds.optionVar(q=option):
                    return
                if cmds.optionVar(exists='viewFlowDisableUVGPU') and cmds.optionVar(q='viewFlowDisableUVGPU'):
                    return
                if not UVPort.bounds(self.view):
                    return
                self.job = self.build(selection)
            deadline = perf_counter() + .005
            while self.job is not None:
                next(self.job)
                if perf_counter() >= deadline:
                    self.prep.start(2)
                    break
        except StopIteration:
            self.job = None
            if not self.valid:
                self.clear_nodes()
        except Exception as exc:
            self.job = None
            self.clear_nodes()
            om.MGlobal.displayWarning('UVSpeed GPU preparation: ' + str(exc))

    def clear_nodes(self):
        for cb in self.callbacks:
            om.MMessage.removeCallback(cb)
        self.callbacks.clear()

    @staticmethod
    def mesh_items(selection):
        seen = set()
        for i in range(selection.length()):
            path, obj = selection.getComponent(i)
            # Normalize to the shape. MDagPath.hasFn also matches a child of a transform.
            if path.node().hasFn(om.MFn.kTransform):
                if path.numberOfShapesDirectlyBelow() != 1:
                    raise ValueError('Ambiguous component path')
                path.extendToShape()
            seen.add(path.fullPathName())
            yield path, obj
        # The editor also shows other meshes in component mode.
        hilite = om.MGlobal.getHiliteList()
        for i in range(hilite.length()):
            parent = hilite.getDagPath(i)
            shape = parent.node().hasFn(om.MFn.kMesh)
            for j in range(1 if shape else parent.numberOfShapesDirectlyBelow()):
                path = om.MDagPath(parent)
                if not shape:
                    path.extendToShape(j)
                if not path.node().hasFn(om.MFn.kMesh) or path.fullPathName() in seen:
                    continue
                if not om.MFnDagNode(path).isIntermediateObject and path.isVisible():
                    seen.add(path.fullPathName())
                    yield path, None

    def build(self, selection):
        import numpy as np
        clock = perf_counter()
        self.clear_nodes()
        lines, points = [], []
        vertices = 0
        self.isolated = isolated(self.panel)
        pack = not option('viewFlowDisableGPUArrayPack')
        for path, obj in self.mesh_items(selection):
            if path.isInstanced() or (obj is not None and obj.apiType() != om.MFn.kMeshMapComponent):
                return False
            mesh = om.MFnMesh(path)
            vertices += mesh.numUVs() + 2 * mesh.numFaceVertices
            if vertices > 8000000:
                return
            u,v = mesh.getUVs()
            counts, indices = mesh.getAssignedUVs()
            if not len(indices):
                continue
            a = np.zeros((len(u),3),np.float32)
            a[:,0],a[:,1] = u,v
            if obj is not None:
                comp = om.MFnSingleIndexedComponent(obj)
                if comp.isComplete:
                    a[:,2] = 1
                else:
                    a[np.asarray(comp.getElements(),dtype=np.int32),2] = 1
            if pack:
                ids, sizes = int_array(indices), int_array(counts)
            else:
                ids = np.asarray(indices,dtype=np.int32)
                sizes = np.asarray(counts,dtype=np.int32)
            sizes = sizes[sizes>0]
            ends = sizes.cumsum()
            other = np.roll(ids,-1)
            other[ends-1] = ids[ends-sizes]
            if self.isolated:
                # Like Maya: no edges of hidden faces, and only their selected UVs.
                corner = np.repeat(shown_faces(path, mesh, np), np.asarray(counts,dtype=np.int32))
                ids,other = ids[corner],other[corner]
                keep = a[:,2] > 0
                keep[ids] = True
                points.append(a[keep])
            else:
                points.append(a)
            lines.append(a[np.column_stack((ids,other)).ravel()])
            self.callbacks.append(om.MNodeMessage.addNodeDirtyCallback(path.node(), self.invalidate))
            yield
        if not lines:
            return False
        grid = []
        for k in range(-10,11):
            grid.extend([(k,-10,-1),(k,10,-1),(-10,k,-1),(10,k,-1)])
        lines.insert(0,np.asarray(grid,dtype=np.float32))
        self.lines = sum(map(len,lines))
        self.points = sum(map(len,points))
        self.data = np.concatenate(lines+points).tobytes()
        self.generation += 1
        self.valid = True
        diagnose('GPU data', bytes=len(self.data), elapsed_ms=round((perf_counter() - clock) * 1000, 1))
        return True

    def begin(self, event, layer=None):
        w = self.view
        if cmds.optionVar(exists='viewFlowDisableUVGPU') and cmds.optionVar(q='viewFlowDisableUVGPU'):
            return False
        if w.devicePixelRatioF()!=1 or (self.window and self.window.failed):
            return False
        if not self.valid:
            if not self.prep.isActive() and self.job is None:
                self.prep.start(400)
            return False
        if self.isolated != isolated(self.panel):
            self.invalidate()
            return False
        bounds = UVPort.bounds(w)
        if not bounds:
            return False
        if self.window is None:
            self.window = UVBuffer(self)
            w.winId()
            if w.windowHandle() is None:
                self.window.deleteLater()
                self.window = None
                return False
            self.window.setParent(w.windowHandle())
        self.window.setGeometry(w.rect())
        self.held = False
        self.rect = self.initial = bounds
        self.button = event.button()
        self.origin = self.last = event.position()
        self.span = 1.
        self.layer = layer
        self.active = True
        return True

    def move(self, event):
        p = event.position()
        l,b,r,t = self.initial
        sx,sy = (r-l)/self.view.width(), (t-b)/self.view.height()
        if self.button == B.MiddleButton:
            d = p-self.origin
            x,y = -d.x()*sx,d.y()*sy
            self.rect = l+x,b+y,r+x,t+y
        else:
            d = p-self.last
            self.span = min(16.,max(.0625,self.span*(1-(d.x()+d.y())/self.view.width())))
            x,y = l+self.origin.x()*sx,t-self.origin.y()*sy
            self.rect = tuple(c+(a-c)*self.span for a,c in zip(self.initial,(x,y,x,y)))
        self.last = p
        if not self.window.isVisible():
            self.window.show()
            self.window.setGeometry(self.view.rect())
        self.window.update()

    def cancel(self):
        self.held = self.active = False
        if self.window is not None and shiboken6.isValid(self.window):
            self.window.hide()
        self.drop_layer()

    def drop_layer(self):
        layer, self.layer = self.layer, None
        if layer:
            layer.give_back()

    def finish(self):
        # Keep the presented front buffer. Hiding the GL child exposes the
        # parent and forces Maya to walk the selection again on button-up.
        self.active = False
        if self.valid and self.window.isVisible() and UVPort.bounds(self.view) == self.initial:
            port = UVPort.find(self.view)
            if port:
                if self.rect != self.initial:
                    UVPort.write(port, (_ct.c_double * 4)(*self.rect))
                self.committed = UVPort.bounds(self.view)
                if self.committed and not (cmds.optionVar(exists='viewFlowNativeOnRelease')
                                           and cmds.optionVar(q='viewFlowNativeOnRelease')):
                    self.held = True
                    self.drop_layer()
                    self.window.update()  # The same picture without the pins, now shown above it.
                    return
        self.cancel()

    def close(self):
        self.cancel()
        if shiboken6.isValid(self.prep):
            self.prep.stop()
            self.prep.deleteLater()
        self.job = None
        self.clear_nodes()
        om.MMessage.removeCallback(self.selection)
        if self.window is not None and shiboken6.isValid(self.window):
            self.window.deleteLater()



class UVPreview(QWidget):
    """Temporary raster preview while Maya owns the actual Alt gesture."""
    MIN_ITEMS = 100
    DISABLE_OPTION = 'viewFlowDisableUVPreview'

    def __init__(self, view, image, origin, button, layer=None):
        super().__init__(view)
        self.layer = layer
        self.camera = layer and layer.camera()
        self.image = image
        self.background = image.toImage().pixelColor(2, 2)
        self.span = 1.0
        self.origin = origin
        self.delta = QPointF()
        self.button = button
        self.setAttribute(Qt.WA_TransparentForMouseEvents)
        self.setAttribute(Qt.WA_NoSystemBackground)
        self.setAttribute(Qt.WA_NativeWindow)
        self.setGeometry(view.rect())
        self.setFocusPolicy(Qt.NoFocus)

    def advance(self, event):
        delta = event.position() - self.origin
        if self.button == B.RightButton:
            # Maya changes the visible UV span incrementally about the press point.
            # Compose those changes before converting back to one native drag.
            step = delta - self.delta
            self.span *= 1.0 - (step.x() + step.y()) / self.width()
            self.span = min(16.0, max(0.0625, self.span))
            offset = QPointF(round(self.width() * (1.0 - self.span)) - delta.x() - delta.y(), 0)
            pending = QMouseEvent(event.type(), event.position() + offset,
                                  event.globalPosition() + offset, event.button(),
                                  event.buttons(), event.modifiers())
        else:
            pending = event.clone()
        self.delta = delta
        if not self.isVisible():
            self.show()
        self.update()
        return pending

    def paintEvent(self, event):
        painter = QPainter(self)
        try:
            painter.fillRect(self.rect(), self.background)
            if self.button == B.MiddleButton:
                painter.translate(self.delta)
            else:
                factor = 1.0 / self.span
                painter.translate(self.origin)
                painter.scale(factor, factor)
                painter.translate(-self.origin)
            painter.drawPixmap(0, 0, self.image)
            if self.layer:
                image = self.layer.picture(self.moved_camera())
                if image is not None:
                    painter.resetTransform()
                    painter.drawImage(0, 0, image)
                    self.layer.take()
        finally:
            painter.end()

    def moved_camera(self):
        l, r, b, t = self.camera
        sx, sy = (r-l)/self.width(), (t-b)/self.height()
        if self.button == B.MiddleButton:
            x, y = -self.delta.x()*sx, self.delta.y()*sy
            return l+x, b+y, r+x, t+y
        x, y = l+self.origin.x()*sx, t-self.origin.y()*sy
        return tuple(c+(a-c)*self.span for a, c in zip((l, b, r, t), (x, y, x, y)))


class ShellBox(QWidget):
    """Show the marquee over a frozen UV canvas without refreshing VP2 on each move."""
    def __init__(self, view, image, start):
        super().__init__(view)
        self.image = image
        self.start = self.end = start
        self.setAttribute(Qt.WA_TransparentForMouseEvents)
        self.setAttribute(Qt.WA_NoSystemBackground)
        self.setAttribute(Qt.WA_NativeWindow)
        self.setFocusPolicy(Qt.NoFocus)
        self.setGeometry(view.rect())

    def paintEvent(self, event):
        painter = QPainter(self)
        try:
            painter.drawPixmap(0, 0, self.image)
            rect = QRectF(self.start, self.end).normalized()
            painter.setPen(QPen(Qt.black, 1))
            painter.drawRect(rect)
            painter.setPen(QPen(Qt.white, 1, Qt.DashLine))
            painter.drawRect(rect)
        finally:
            painter.end()


class ShellIndex:
    """One mesh in UV space. Keep only owned arrays, never live DAG references."""
    def __init__(self, mesh, arrays, np, raw=None):
        u, v, counts, ids = arrays
        self.arrays = arrays
        self.raw = raw
        self.size, all_shells = mesh.getUvShellsIds()
        self.all_shells = np.array(all_shells, dtype=np.int32)
        starts = counts.cumsum() - counts
        self.faces = self.all_shells[ids[starts]]
        if not np.array_equal(self.all_shells[ids], np.repeat(self.faces, counts)):
            raise ValueError('Inconsistent UV shell assignment')
        # Wrap each polygon independently. UV seams must never be bridged.
        nxt = np.roll(ids, -1)
        nxt[starts + counts - 1] = ids[starts]
        self.u, self.v, self.counts, self.ids, self.nxt = u, v, counts, ids, nxt
        self.shells = self.all_shells[ids]
        self.starts = starts
        self.node = None
        self._measure()

    def _measure(self):
        """Everything that depends on UV coordinates."""
        face_x, face_y = self.u[self.ids], self.v[self.ids]
        self.bounds = (float(face_x.min()), float(face_x.max()),
                       float(face_y.min()), float(face_y.max()))
        self._shell_bounds = None
        self._legacy = None
        self._edges = None

    def moved(self, u, v, raw):
        """The same UV layout with other coordinates. A new object, so the old batch is never reused."""
        new = copy.copy(self)
        new.u, new.v = u, v
        new.arrays = u, v, self.counts, self.ids
        new.raw = raw[:2] + self.raw[2:]
        new._measure()
        return new

    def _ensure_shell_bounds(self, np):
        if self._shell_bounds is not None:
            return self._shell_bounds
        # Bounds over unique used UVs, not over every face-vertex occurrence.
        used = np.zeros(len(self.u), bool)
        used[self.ids] = True
        ux, vy = self.u[used], self.v[used]
        us = self.all_shells[used]
        order = np.argsort(us, kind='stable')
        s = us[order]
        present, first = np.unique(s, return_index=True)
        ux, vy = ux[order], vy[order]
        x0 = np.full(self.size, np.inf)
        x1 = np.full(self.size, -np.inf)
        y0 = np.full(self.size, np.inf)
        y1 = np.full(self.size, -np.inf)
        x0[present] = np.minimum.reduceat(ux, first)
        x1[present] = np.maximum.reduceat(ux, first)
        y0[present] = np.minimum.reduceat(vy, first)
        y1[present] = np.maximum.reduceat(vy, first)
        self._shell_bounds = (x0, x1, y0, y1)
        return self._shell_bounds

    def _ensure_legacy(self, np):
        if self._legacy is not None:
            return self._legacy
        u, v = self.u, self.v
        x, y = u[self.ids].astype(float), v[self.ids].astype(float)
        dx, dy = u[self.nxt]-x, v[self.nxt]-y
        ex, ey = np.abs(dx), np.abs(dy)
        mx, my = x + dx*.5, y + dy*.5
        self._legacy = (x, y, dx, dy, ex, ey, mx, my)
        return self._legacy

    def _ensure_edges(self, np):
        if self._edges is not None:
            return self._edges
        u, v = self.u, self.v
        x = u[self.ids].astype(float)
        y = v[self.ids].astype(float)
        dx = u[self.nxt].astype(float) - x
        dy = v[self.nxt].astype(float) - y
        self._edges = (x, y, dx, dy)
        return self._edges

    def _pick_legacy(self, rect, eps, np):
        left, right, bottom, top = rect
        x0, x1, y0, y1 = self.bounds
        if x0 > right+eps or x1 < left-eps or y0 > top+eps or y1 < bottom-eps:
            return []
        if x0 > left+eps and x1 < right-eps and y0 > bottom+eps and y1 < top-eps:
            return list(range(len(self.faces)))
        x, y, dx, dy, ex, ey, mx, my = self._ensure_legacy(np)
        w,h = (right-left)*.5, (top-bottom)*.5
        px,py = mx-(left+w), my-(bottom+h)
        margin = np.minimum(w+.5*ex-np.abs(px), h+.5*ey-np.abs(py))
        normal = w*ey+h*ex-np.abs(px*dy-py*dx)
        tol = eps*(ex+ey)
        hit = np.zeros(self.size, bool)
        hit[self.shells[(margin>eps) & ((normal>tol) | ((ex+ey)==0))]] = True
        pending = ~hit[self.shells]
        if np.any(pending & (margin>=-eps) & (normal>=-tol)):
            return None
        if pending.any():
            cross = ((y>bottom) != (y+dy>bottom)) & pending
            ray = ((left-x)*dy < (bottom-y)*dx) == (dy>0)
            if np.bitwise_xor.reduceat(cross & ray, self.starts).any():
                return None
        return np.flatnonzero(hit[self.faces]).tolist()

    def _pick_shells(self, rect, eps, np):
        left, right, bottom, top = rect
        x0, x1, y0, y1 = self.bounds
        if x0 > right+eps or x1 < left-eps or y0 > top+eps or y1 < bottom-eps:
            return []
        if x0 > left+eps and x1 < right-eps and y0 > bottom+eps and y1 < top-eps:
            return list(range(len(self.faces)))
        sx0, sx1, sy0, sy1 = self._ensure_shell_bounds(np)
        outside = ((sx0 > right+eps) | (sx1 < left-eps) |
                   (sy0 > top+eps) | (sy1 < bottom-eps))
        inside = ((sx0 > left+eps) & (sx1 < right-eps) &
                  (sy0 > bottom+eps) & (sy1 < top-eps))
        boundary = ~(outside | inside)
        if not boundary.any():
            return np.flatnonzero(inside[self.faces]).tolist()
        # Exact segment-vs-box SAT only for shells whose bounds meet the box.
        bmask = boundary[self.shells]
        sf = self.shells[bmask]
        ids_b, nxt_b = self.ids[bmask], self.nxt[bmask]
        u, v = self.u, self.v
        x = u[ids_b].astype(float)
        y = v[ids_b].astype(float)
        dx, dy = u[nxt_b].astype(float)-x, v[nxt_b].astype(float)-y
        ex, ey = np.abs(dx), np.abs(dy)
        w,h = (right-left)*.5, (top-bottom)*.5
        px,py = x+dx*.5-(left+w), y+dy*.5-(bottom+h)
        margin = np.minimum(w+.5*ex-np.abs(px), h+.5*ey-np.abs(py))
        normal = w*ey+h*ex-np.abs(px*dy-py*dx)
        tol = eps*(ex+ey)
        hit = np.zeros(self.size, bool)
        hit[sf[(margin>eps) & ((normal>tol) | ((ex+ey)==0))]] = True
        unresolved = boundary & ~hit
        if not unresolved.any():
            return np.flatnonzero((inside | hit)[self.faces]).tolist()
        umask = unresolved[sf]
        if np.any(umask & (margin>=-eps) & (normal>=-tol)):
            return None
        if umask.any():
            # Keep exact per-polygon grouping for the box-inside-polygon check.
            full_pos = np.flatnonzero(bmask)
            cross = ((y>bottom) != (y+dy>bottom)) & umask
            ray = ((left-x)*dy < (bottom-y)*dx) == (dy>0)
            vals = np.zeros(len(self.ids), bool)
            vals[full_pos] = cross & ray
            if np.bitwise_xor.reduceat(vals, self.starts).any():
                return None
        return np.flatnonzero((inside | hit)[self.faces]).tolist()

    def pick(self, rect, eps, np, shell_bounds=None):
        if shell_bounds is None:
            option = 'viewFlowDisableMarqueeShellBounds'
            try:
                from maya import cmds
                shell_bounds = not (cmds.optionVar(exists=option)
                                    and cmds.optionVar(q=option))
            except Exception:
                shell_bounds = True
        if shell_bounds:
            return self._pick_shells(rect, eps, np)
        return self._pick_legacy(rect, eps, np)


class MultiMeshUV:
    """Idle-built UV snapshot shared by Q picking and the static W background."""
    LIMIT = 4000000  # Face vertices and UVs of all meshes.
    RETRY = 2, 60  # Seconds before the first retry after an error, and at most. The wait doubles.

    def __init__(self, owner):
        self.owner = owner
        self.timer = QTimer(owner)
        self.timer.setSingleShot(True)
        self.timer.timeout.connect(self.step)
        self.callbacks = []
        self.paths = []
        self.items = []
        self.dirty = set()
        self.clicks = 0
        self.decisions = {}
        self.learn = QTimer(owner)
        self.learn.setSingleShot(True)
        self.learn.timeout.connect(self.remember)
        self.pending = None
        self.last_error = ''
        self.ready = False
        self.failed = False
        self.bad = None  # Number of the mesh behind the failure, None if it was not a mesh.
        self.delay = self.retry = 0  # Seconds to wait after a failure, and when that ends.
        self.boxes = self.batch = None  # The meshes of the index joined into one, see combine().
        self.stale = False
        self.version = 0  # Changes with any indexed UV, so a drag can tell its snapshot is still current.

    def clear(self):
        self.timer.stop()
        self.learn.stop()
        self.decisions.clear()
        self.pending = None
        self.ready = self.failed = False
        for cb in self.callbacks:
            try:
                om.MMessage.removeCallback(cb)
            except RuntimeError:
                pass
        self.callbacks.clear()
        self.paths.clear()
        self.items.clear()
        self.dirty.clear()
        self.boxes = self.batch = None
        self.stale = False
        self.version += 1

    def matches(self, h):
        return (self.ready and len(self.paths) == h.length() and
                all(h.getDagPath(i) == path and path.isValid() and path.isVisible()
                    for i,path in enumerate(self.paths)))

    def schedule(self):
        if self.timer.isActive() or self.owner.gpu_move.active:
            return
        try:
            h = om.MGlobal.getHiliteList()
            # Q picks from it for 100 meshes and more, the GPU move needs it for any group of meshes.
            least = 2 if option(GPUMove.OPTION) else 100
            if (not self.owner.view.isVisible() or not least <= h.length() <= 5000
                    or not cmds.selectMode(q=True, component=True)
                    or not cmds.selectType(q=True, meshUVShell=True)
                    or option('viewFlowDisableMultiMesh')):
                if self.paths:
                    self.clear()
                return
            delay = self.RETRY[0]
            if len(self.paths) == h.length() and all(
                    h.getDagPath(i) == path for i,path in enumerate(self.paths)):
                if not self.failed:
                    if self.dirty:
                        self.timer.start(1)
                    return
                if perf_counter() < self.retry or QApplication.mouseButtons() != B.NoButton:
                    return
                delay = min(self.delay*2, self.RETRY[1])
                if not self.repaired():
                    self.delay, self.retry = delay, perf_counter()+delay
                    return
            self.clear()
            self.last_error = ""
            self.paths = [h.getDagPath(i) for i in range(h.length())]
            self.cost = 0
            self.delay = delay
            self.timer.start(1)
        except Exception as exc:
            self.last_error = str(exc)
            self.clear()

    def changed(self, node, i):
        self.dirty.add(i)

    @staticmethod
    def raw(mesh):
        return tuple(struct.pack('<%d%s' % (len(arr),fmt), *arr)
                     for arr,fmt in zip((*mesh.getUVs(),*mesh.getAssignedUVs()), 'ffii'))

    def inspect(self, i):
        """(path, mesh, cost) of a mesh that the index supports. Does not read its UVs."""
        path = om.MDagPath(self.paths[i])
        if path.node().hasFn(om.MFn.kTransform):
            if path.numberOfShapesDirectlyBelow() != 1:
                raise ValueError('multiple shapes')
            path.extendToShape()
        if (not path.node().hasFn(om.MFn.kMesh) or path.isInstanced() or
                path.isTemplated() or not path.isVisible()):
            raise ValueError('unsupported mesh ' + path.partialPathName())
        mesh = om.MFnMesh(path)
        if mesh.isIntermediateObject or len(mesh.getUVSetNames()) != 1:
            raise ValueError('several UV sets on ' + path.partialPathName())
        cost = mesh.numFaceVertices + mesh.numUVs()
        if cost > 1000000:
            raise ValueError('too many UVs for the index at ' + path.partialPathName())
        return path, mesh, cost

    @staticmethod
    def arrays(path, mesh, raw, np):
        arrays = tuple(np.frombuffer(a, dtype=t) for a,t in zip(raw, ('f4','f4','i4','i4')))
        u,v,c,ids = arrays
        if (not len(c) or c.min()<3 or len(ids)!=mesh.numFaceVertices or not len(u)
                or len(u)!=len(v) or ids.min()<0 or ids.max()>=len(u)
                or not np.isfinite(u).all() or not np.isfinite(v).all()):
            raise ValueError('invalid UVs on ' + path.partialPathName())
        return arrays

    def repaired(self):
        """Look at the mesh behind the failure alone: a full build is useless while it is still bad."""
        i = self.bad
        if i is None:
            return True
        try:
            import numpy as np
            path, mesh, cost = self.inspect(i)
            self.arrays(path, mesh, self.raw(mesh), np)
        except Exception as exc:
            self.last_error = str(exc)
            return False
        # Over the common limit another mesh has to shrink, and its callback tells about that.
        old = self.items[i].cost if i < len(self.items) else 0
        return bool(self.dirty) or self.cost - old + cost <= self.LIMIT

    def read(self, i, np):
        path, mesh, cost = self.inspect(i)
        old = self.items[i] if i < len(self.items) else None
        if old and (not old.path.isValid() or old.path != path):
            raise ValueError('changed shape')
        total = self.cost + cost - (old.cost if old else 0)
        if total > self.LIMIT:
            raise ValueError('too many UVs for the index at ' + path.partialPathName())
        raw = self.raw(mesh)
        if old and old.raw == raw:
            return
        arrays = u,v,c,ids = self.arrays(path, mesh, raw, np)
        same = old is not None and raw[2:] == old.raw[2:] and len(raw[0]) == len(old.raw[0])
        if same:
            item = old.moved(u,v,raw)
        else:
            item = ShellIndex(mesh, arrays, np, raw)
            item.path = path
            item.labels = np.full(len(u),-1,np.int32)  # Shell of every UV, -1 for UVs no face uses.
            item.labels[ids] = item.shells
            item.pairs, item.rim = uv_edges(ids,item.nxt,item.labels,np)
        item.cost, self.cost = cost, total
        a,b = u[ids],v[ids]
        item.boxes = np.column_stack([fn.reduceat(coords,item.starts) for coords in (a,b)
                                      for fn in (np.minimum,np.maximum)])
        self.version += 1
        if old:
            self.items[i] = item
            if not same:
                self.stale = True
            elif self.ready and not self.stale:
                self.boxes[self.offsets[i]:self.offsets[i+1]] = item.boxes
                b = self.batch
                xy = b['xy'][b['uv_start'][i]:b['uv_start'][i+1]] = np.column_stack((u,v))
                b['lines'][b['pair_start'][i]:b['pair_start'][i+1]] = xy[item.pairs].reshape(-1,4)
                b['borders'][b['rim_start'][i]:b['rim_start'][i+1]] = xy[item.pairs[item.rim]].reshape(-1,4)
        else:
            self.callbacks.append(om.MNodeMessage.addNodeDirtyCallback(path.node(), self.changed, i))
            self.items.append(item)

    def combine(self,np):
        """Join the meshes into one with common UV, face and shell numbers. A drag only masks it."""
        items = self.items
        def starts(sizes):
            return np.cumsum([0]+list(sizes))
        def join(name, first):
            arrays = [getattr(e,name) for e in items]
            shift = np.repeat(first[:-1],[len(a) for a in arrays])
            return np.concatenate(arrays)+(shift if arrays[0].ndim==1 else shift[:,None])
        uv_start,shell_start = starts(len(e.u) for e in items),starts(e.size for e in items)
        labels = np.concatenate([e.labels for e in items])
        shift = np.repeat(shell_start[:-1],[len(e.u) for e in items])
        counts = np.concatenate([e.counts for e in items])
        faces = join('faces',shell_start)
        size = int(shell_start[-1])
        labels = np.where(labels<0,size,labels+shift)  # Shell number `size` means unused.
        pairs, rim = join('pairs',uv_start), np.concatenate([e.rim for e in items])
        xy = np.column_stack([np.concatenate([getattr(e,k) for e in items]) for k in 'uv'])
        self.offsets = starts(len(e.boxes) for e in items)
        self.boxes = np.concatenate([e.boxes for e in items])
        self.batch = dict(
            xy=xy, counts=counts, starts=counts.cumsum()-counts, ids=join('ids',uv_start), faces=faces,
            labels=labels, total=np.bincount(faces,minlength=size+1), uv_start=uv_start, face_start=self.offsets,
            lines=xy[pairs].reshape(-1,4), borders=xy[pairs[rim]].reshape(-1,4),
            line_shell=shell_starts(labels[pairs[:,0]],size,np),
            border_shell=shell_starts(labels[pairs[rim,0]],size,np),
            pair_start=starts(len(e.pairs) for e in items), rim_start=starts(np.count_nonzero(e.rim) for e in items))
        self.numbers = {}  # Mesh node to its places in the index.
        for i,e in enumerate(items):
            self.numbers.setdefault(om.MObjectHandle(e.path.node()).hashCode(),[]).append(i)
        self.stale = False

    def step(self):
        i = None
        try:
            import numpy as np
            if self.owner.gpu_move.active or QApplication.mouseButtons() != B.NoButton:
                self.timer.start(100)
                return
            end = perf_counter()+.005
            while len(self.items)<len(self.paths) or self.dirty:
                i = len(self.items) if len(self.items)<len(self.paths) else self.dirty.pop()
                self.read(i, np)
                if perf_counter()>end:
                    self.timer.start(1)
                    return
            i = None
            if not self.ready or self.stale:
                self.combine(np)
                self.ready = True
            self.delay = self.RETRY[0]
        except Exception as exc:
            self.last_error = str(exc)
            self.ready = False
            self.failed = True  # schedule() tries again later.
            self.bad, self.retry = i, perf_counter()+self.delay

    def usable(self):
        # Stale: the timer has read a mesh with other shells but not joined it, so the bounds are old.
        if not self.ready or self.stale or option('viewFlowDisableMultiMesh'):
            return False
        if len(self.dirty)>8:
            return False
        if self.dirty:
            self.step_now()
        return not self.dirty and not self.stale and self.matches(om.MGlobal.getHiliteList())

    def step_now(self):
        import numpy as np
        try:
            while self.dirty:
                self.read(self.dirty.pop(),np)
            if self.stale:
                self.combine(np)
        except Exception as exc:
            self.last_error = str(exc)
            self.clear()

    def problem(self):
        """Why the index cannot serve a drag, or None. Edited meshes are read again first."""
        if option('viewFlowDisableMultiMesh'):
            return 'multi mesh index is switched off'
        if self.ready and (self.dirty or self.stale):
            self.step_now()
        if not self.ready:
            reason = 'index: ' + self.last_error if self.last_error else 'index not ready'
            if self.failed:
                self.clear()  # The mesh may have been fixed since. Try again for the next press.
            self.schedule()
            return reason
        if not self.matches(om.MGlobal.getHiliteList()):
            self.schedule()
            return 'index not ready'
        return None

    def remember(self):
        """Only learn a native tie-break when Maya actually returned one matching shell."""
        import numpy as np
        pending, self.pending = self.pending, None
        if not pending or not self.ready:
            return
        key, i, hits = pending
        try:
            selection = om.MGlobal.getActiveSelectionList()
            if selection.length()!=1:
                return
            path,obj = selection.getComponent(0)
            item = self.items[i]
            if path != item.path or obj.apiType()!=om.MFn.kMeshPolygonComponent:
                return
            picked = sorted(om.MFnSingleIndexedComponent(obj).getElements())
            for shell in hits:
                if picked == np.flatnonzero(item.faces==shell).tolist():
                    if len(self.decisions)>=128:
                        self.decisions.pop(next(iter(self.decisions)))
                    self.decisions[key] = shell
                    return
        except (RuntimeError,IndexError):
            return

    def pick(self, event):
        import numpy as np
        if not self.usable():
            return None
        view = self.owner.view
        bounds = UVPort.bounds(view)
        if not bounds:
            return None
        l,b,r,t = bounds
        dx,dy = (r-l)/view.width(), (t-b)/view.height()
        x,y = l+dx*event.position().x(), t-dy*(event.position().y()+1)
        pad = max(dx,dy)*max(2,cmds.selectPref(q=True,clickBoxSize=True))
        lo,hi,bot,top = self.boxes.T
        candidates = np.flatnonzero((lo<=x+pad)&(hi>=x-pad)&(bot<=y+pad)&(top>=y-pad))
        candidates = np.unique(np.searchsorted(self.offsets,candidates,side='right')-1)
        if len(candidates)>48:
            return None
        hit = None
        for i in candidates:
            e = self.items[i]
            if (not e.path.isValid() or e.path.isTemplated() or not e.path.isVisible()
                    or self.raw(om.MFnMesh(e.path)) != e.raw):
                self.dirty.add(int(i))
                return None
            ax,ay = e.u[e.ids],e.v[e.ids]
            bx,by = e.u[e.nxt],e.v[e.nxt]
            # Near an edge defer to Maya, including its click-box tolerance.
            vx,vy = bx-ax,by-ay
            u = np.clip(((x-ax)*vx+(y-ay)*vy)/np.maximum(vx*vx+vy*vy,1e-30),0,1)
            if np.any((ax+u*vx-x)**2+(ay+u*vy-y)**2 <= pad*pad):
                return None
            cross = ((ay>y)!=(by>y)) & (((x-ax)*vy < (y-ay)*vx)==(vy>0))
            inside = np.flatnonzero(np.add.reduceat(cross,e.starts)%2)
            if not len(inside):
                continue
            if hit is not None:
                return None
            hit = int(i),tuple(np.unique(e.faces[inside]))
        if hit is None:
            return None
        i,hits = hit
        item = self.items[i]
        if len(hits)>1:
            # Do not guess the draw order of coincident mirrored shells.
            if len(candidates)!=1 or om.MGlobal.getActiveSelectionList().length():
                return None
            key = (i,x,y,dx,dy,pad,hits,tuple(hash(a) for a in item.raw))
            shell = self.decisions.get(key)
            if shell is None:
                self.pending = key,i,hits
                self.learn.start(0)
                return None
        else:
            shell = hits[0]
        comp = om.MFnSingleIndexedComponent()
        obj = comp.create(om.MFn.kMeshPolygonComponent)
        comp.addElements(np.flatnonzero(item.faces==shell).tolist())
        found = om.MSelectionList()
        found.add((item.path,obj))
        return found


class ShellMarquee:
    def __init__(self, owner):
        self.owner = owner
        self.view = owner.view
        self.press = self.move = self.box = None
        self.passed = False  # Maya already has the press. Only the rectangle is drawn here.
        self.fast = self.native = 0
        self.fast_ordered = 0
        self.fast_unordered = 0
        self.native_reason = {}
        self._refusal = None
        self._tso_at_press = None
        self._ordered_at_press = False
        self._mutation_started = False
        self._ordered_failed = False
        self.index = {}
        self.builds = 0
        self.stats = {}
        self._batch_entries = []
        self._batch = None

    @classmethod
    def _ordered_enabled(cls):
        option = 'viewFlowOrderedMarquee'
        return not cmds.optionVar(exists=option) or bool(cmds.optionVar(q=option))

    def _refuse(self, reason):
        self._refusal = reason
        return None

    def _note_native(self, reason):
        self.native_reason[reason] = self.native_reason.get(reason, 0) + 1

    def _apply_selection(self, selection, ordered):
        """Apply once. Once selectCommand starts, never replay the gesture."""
        self._mutation_started = True
        try:
            om.MGlobal.selectCommand(selection, om.MGlobal.kReplaceList)
        except Exception as exc:
            self._note_native('ordered_apply_exception' if ordered
                              else 'unordered_apply_exception')
            if ordered:
                self._ordered_failed = True
            try:
                self.clear()
            except Exception:
                self.press = self.move = self.box = None
            self._mutation_started = False
            om.MGlobal.displayWarning('UVSpeed marquee apply: ' +
                                      type(exc).__name__ + ': ' + str(exc))
            return False
        try:
            self.clear()
        except Exception as exc:
            self.press = self.move = self.box = None
            om.MGlobal.displayWarning('UVSpeed marquee clear: ' +
                                      type(exc).__name__ + ': ' + str(exc))
        self._mutation_started = False
        diagnose('marquee', path='UVSpeed', **self.stats)
        return True

    def eligible(self):
        option = 'viewFlowDisableMarquee'
        if (self.view.devicePixelRatioF() != 1
                or cmds.currentCtx() != 'selectSuperContext'
                or not cmds.selectMode(q=True, component=True)
                or not cmds.selectType(q=True, meshUVShell=True)
                or cmds.selectPref(q=True, paintSelect=True)
                or cmds.selectPref(q=True, clickDrag=True)
                or (cmds.optionVar(exists=option) and cmds.optionVar(q=option))):
            return False
        hilite = om.MGlobal.getHiliteList()
        if hilite.length() >= 100:
            return True
        # Smaller sets use only the lightweight rectangle. Maya still picks.
        total = 0
        for i in range(hilite.length()):
            path = hilite.getDagPath(i)
            if path.node().hasFn(om.MFn.kTransform):
                if path.numberOfShapesDirectlyBelow() != 1:
                    continue
                path.extendToShape()
            if path.node().hasFn(om.MFn.kMesh):
                total += om.MFnMesh(path).numUVs()
                if total >= 8000:
                    return True
        return False

    def _ensure_batch(self, entries, np):
        if self._batch is not None and self._batch_entries == entries:
            return self._batch
        n = len(entries)
        if not n:
            self._batch_entries = []
            self._batch = None
            return None
        sx0, sx1, sy0, sy1 = [], [], [], []
        fv_x, fv_y, fv_dx, fv_dy, fv_shell = [], [], [], [], []
        face_shell, starts = [], []
        face_off = [0]
        sh = 0
        st = 0
        for entry in entries:
            a0, a1, b0, b1 = entry._ensure_shell_bounds(np)
            sx0.append(a0)
            sx1.append(a1)
            sy0.append(b0)
            sy1.append(b1)
            base = sh
            sh += entry.size
            x, y, dx, dy = entry._ensure_edges(np)
            fv_x.append(x)
            fv_y.append(y)
            fv_dx.append(dx)
            fv_dy.append(dy)
            fv_shell.append(entry.shells + base)
            face_shell.append(entry.faces + base)
            face_off.append(face_off[-1] + len(entry.faces))
            starts.append(entry.starts + st)
            st += len(entry.ids)
        batch = {
            'n': n,
            'nshells': sh,
            'sx0': np.concatenate(sx0),
            'sx1': np.concatenate(sx1),
            'sy0': np.concatenate(sy0),
            'sy1': np.concatenate(sy1),
            'fv_x': np.concatenate(fv_x),
            'fv_y': np.concatenate(fv_y),
            'fv_dx': np.concatenate(fv_dx),
            'fv_dy': np.concatenate(fv_dy),
            'fv_shell': np.concatenate(fv_shell).astype(np.int32),
            'face_shell': np.concatenate(face_shell).astype(np.int32),
            'face_off': np.array(face_off, dtype=np.int64),
            'starts': np.concatenate(starts).astype(np.int64),
        }
        self._batch_entries = list(entries)
        self._batch = batch
        return batch

    def _pick_batch(self, batch, rect, eps, np):
        left, right, bottom, top = rect
        sx0, sx1, sy0, sy1 = batch['sx0'], batch['sx1'], batch['sy0'], batch['sy1']
        outside = ((sx0 > right+eps) | (sx1 < left-eps) |
                   (sy0 > top+eps) | (sy1 < bottom-eps))
        inside = ((sx0 > left+eps) & (sx1 < right-eps) &
                  (sy0 > bottom+eps) & (sy1 < top-eps))
        boundary = ~(outside | inside)
        if not boundary.any():
            chosen = inside
        else:
            fv_shell = batch['fv_shell']
            bfv = boundary[fv_shell]
            bmask = np.flatnonzero(bfv)
            sf = fv_shell[bmask]
            x = batch['fv_x'][bmask]
            y = batch['fv_y'][bmask]
            dx = batch['fv_dx'][bmask]
            dy = batch['fv_dy'][bmask]
            ex, ey = np.abs(dx), np.abs(dy)
            w, h = (right-left)*.5, (top-bottom)*.5
            px = x + dx*.5 - (left+w)
            py = y + dy*.5 - (bottom+h)
            margin = np.minimum(w+.5*ex - np.abs(px), h+.5*ey - np.abs(py))
            normal = w*ey + h*ex - np.abs(px*dy - py*dx)
            tol = eps*(ex+ey)
            hit = np.zeros(batch['nshells'], bool)
            hit[sf[(margin > eps) & ((normal > tol) | ((ex+ey) == 0))]] = True
            unresolved = boundary & ~hit
            if unresolved.any():
                umask = unresolved[sf]
                if np.any(umask & (margin >= -eps) & (normal >= -tol)):
                    return None
                if umask.any():
                    cross = ((y > bottom) != (y+dy > bottom)) & umask
                    ray = (((left-x)*dy < (bottom-y)*dx) == (dy > 0))
                    vals = np.zeros(len(fv_shell), bool)
                    vals[bmask[cross & ray]] = True
                    if np.bitwise_xor.reduceat(vals, batch['starts']).any():
                        return None
            chosen = inside | hit
        fmask = chosen[batch['face_shell']]
        idx = np.flatnonzero(fmask)
        n = batch['n']
        out = [[] for _ in range(n)]
        if idx.size:
            face_off = batch['face_off']
            mids = np.searchsorted(face_off, idx, side='right') - 1
            cnt = np.bincount(mids, minlength=n)
            nz = np.flatnonzero(cnt)
            local = idx - face_off[:-1][mids]
            st = np.empty(n+1, np.int64)
            st[0] = 0
            np.cumsum(cnt, out=st[1:])
            for i in nz:
                out[i] = local[st[i]:st[i+1]].tolist()
        return out

    def native_context(self, count, unknown=False):
        """Why Maya must pick itself, or None. Checked on press and again on release."""
        # Constraints, modifiers and nonstandard display modes stay native.
        if (count < 100
                # Maya keeps the isolate set in the scene even when the filter is off.
                or isolated(self.owner.panel, unknown)
                or option('textureWindowShaderFacesMode') != 0
                or cmds.selectType(q=True, polymeshFace=True)
                or cmds.selectType(q=True, polymeshUV=True)):
            return 'unsupported_selection_context'
        mode = cmds.polySelectConstraint(q=True, mode=True)
        if (mode not in (0, [0], (0,))
                or cmds.symmetricModelling(q=True,symmetry=True)):
            return 'constraint_or_symmetry_active'
        return None

    def serves(self, event):
        """Hold a press back only when the release can be served, so Maya never gets it late or twice."""
        if not option('viewFlowMarqueeGateAtPress', 1):
            return True
        hilite = om.MGlobal.getHiliteList()
        return (event.modifiers() == K.NoModifier
                and self.native_context(hilite.length(), True) is None
                and all(hilite.getDagPath(i).isVisible() for i in range(hilite.length())))

    def enclosed(self):
        clock = perf_counter()
        hilite = om.MGlobal.getHiliteList()
        reason = self.native_context(hilite.length())
        if reason:
            return self._refuse(reason)
        view = self.view
        bounds = UVPort.bounds(view)
        if not bounds:
            return self._refuse('uvport_no_bounds')
        l,b,r,t = bounds
        dx,dy = (r-l)/view.width(), (t-b)/view.height()
        rect = QRectF(self.press.position(), self.move.position()).normalized()
        if min(rect.width(), rect.height()) < 4 or not QRectF(view.rect()).contains(rect):
            return self._refuse('rect_outside_or_too_small')
        left,right = l+dx*rect.left(),l+dx*rect.right()
        # Maya flips integer Qt coordinates with height - 1 - y.
        bottom,top = t-dy*(rect.bottom()+1),t-dy*(rect.top()+1)
        try:
            import numpy as np
        except ImportError:
            return self._refuse('numpy_unavailable')
        eps = max(dx,dy)*0.001
        shell_bounds = not option('viewFlowDisableMarqueeShellBounds')
        current = {}
        budget = 8000000
        found = om.MSelectionList()
        t_read = t_pick = t_pack = 0.0
        built = moved = 0
        picked = 0
        entries = []
        paths = []
        pack = struct.pack
        dtypes = (np.float32, np.float32, np.int32, np.int32)
        for i in range(hilite.length()):
            path = hilite.getDagPath(i)
            node = path.node()
            if node.hasFn(om.MFn.kTransform):
                if path.numberOfShapesDirectlyBelow() != 1:
                    return self._refuse('unsupported_transform_shapes')
                path.extendToShape()
                node = path.node()
            if not node.hasFn(om.MFn.kMesh):
                return self._refuse('non_mesh_path')
            if path.isInstanced():
                return self._refuse('instanced_path')
            if not path.isVisible():
                return self._refuse('invisible_path')
            mesh = om.MFnMesh(path)
            if mesh.isIntermediateObject:
                return self._refuse('intermediate_path')
            if path.isTemplated():
                return self._refuse('templated_path')
            corners = mesh.numFaceVertices
            budget -= mesh.numUVs() + corners
            if budget < 0:
                return self._refuse('mesh_budget_exceeded')
            # Verify exact input on every gesture, including UV edits, Undo, set
            # switches and history evaluation even when no dirty callback fires.
            t0 = perf_counter()
            ua, va = mesh.getUVs()
            ca, ia = mesh.getAssignedUVs()
            if (not option('viewFlowDisableMarqueePrecheck') and
                    (not len(ia) or len(ia) != corners or len(ca) != mesh.numPolygons or len(ua) != len(va))):
                return self._refuse('invalid_mesh_arrays')
            raws = (pack('<%df' % len(ua), *ua),
                    pack('<%df' % len(va), *va),
                    pack('<%di' % len(ca), *ca),
                    pack('<%di' % len(ia), *ia))
            if not len(ia) or len(ia) != corners or len(ca) != mesh.numPolygons:
                return self._refuse('invalid_mesh_arrays')
            key = (path.fullPathName(), mesh.currentUVSetName())
            entry = self.index.get(key)
            if entry is None or raws != entry.raw:
                arrays = tuple(np.frombuffer(a, dtype=dt) for a, dt in zip(raws, dtypes))
                u,v,counts,ids = arrays
                if (counts.min() < 3 or not np.isfinite(u).all() or
                        not np.isfinite(v).all()):
                    return self._refuse('invalid_mesh_arrays')
                if (entry is not None and raws[2:] == entry.raw[2:] and len(raws[0]) == len(entry.raw[0])
                        and entry.node.isValid() and entry.node.object() == node
                        and not option('viewFlowDisableMarqueeRebind')):
                    entry = entry.moved(u, v, raws)
                    moved += 1
                else:
                    entry = ShellIndex(mesh, arrays, np, raws)
                    entry.node = om.MObjectHandle(node)
                    self.builds += 1
                    built += 1
            t_read += perf_counter() - t0
            current[key] = entry
            entries.append(entry)
            paths.append(path)
        if shell_bounds:
            t0 = perf_counter()
            batch = self._ensure_batch(entries, np)
            face_lists = (None if batch is None
                          else self._pick_batch(batch, (left,right,bottom,top), eps, np))
            t_pick += perf_counter() - t0
            if face_lists is None:
                return self._refuse('geometry_ambiguous')
        else:
            face_lists = []
            for entry in entries:
                t0 = perf_counter()
                faces = entry.pick((left,right,bottom,top), eps, np, False)
                t_pick += perf_counter() - t0
                if faces is None:
                    return self._refuse('geometry_ambiguous')
                face_lists.append(faces)
        t0 = perf_counter()
        comp = om.MFnSingleIndexedComponent()
        for path, faces in zip(paths, face_lists):
            if faces:
                picked += len(faces)
                obj = comp.create(om.MFn.kMeshPolygonComponent)
                comp.addElements(faces)
                found.add((path,obj))
        t_pack = perf_counter() - t0
        self.index = current
        self.stats = {'total_ms': round((perf_counter()-clock)*1000, 3),
                      'read_ms': round(t_read*1000, 3),
                      'pick_ms': round(t_pick*1000, 3),
                      'pack_ms': round(t_pack*1000, 3),
                      'built': built, 'moved': moved, 'faces': picked,
                      'shell_bounds': shell_bounds,
                      'hit': found.length() > 0}
        # A valid replace rectangle without hits clears the active selection.
        # Keep Maya's no-op history when the selection is already empty.
        if not found.length() and not om.MGlobal.getActiveSelectionList().length():
            return self._refuse('already_empty')
        self._refusal = None
        return found

    def clear(self):
        if self.box is not None and shiboken6.isValid(self.box):
            self.box.hide()
            self.box.deleteLater()
        self.press = self.move = self.box = None
        self.passed = False
        self._tso_at_press = None
        self._ordered_at_press = False
        self._mutation_started = False

    def replay(self, reason='replayed'):
        passed = self.passed
        events = None if passed else self.press, self.move
        self.clear()
        self.owner.sending = True
        # ShellShifter's segment picker already saw this gesture. A second press would stay open in it.
        picker = None if passed else getattr(sys.modules.get('uv_straight_pick'), '_session', None)
        if picker is not None:
            picker.replaying_press = True
        try:
            for event in events:
                if event is not None:
                    QApplication.sendEvent(self.view,event)
        finally:
            self.owner.sending = False
            if picker is not None:
                picker.replaying_press = False
        self.native += 1
        self._note_native(reason)
        diagnose('marquee', path='Maya', reason=reason, press_sent_again=not passed)

    def handle(self, event):
        kind = event.type()
        if self.press is None:
            if (kind == E.MouseButtonPress and event.button() == B.LeftButton
                    and event.buttons() == B.LeftButton
                    and event.modifiers() in (K.NoModifier, K.ShiftModifier, K.ControlModifier,
                                              K.ShiftModifier | K.ControlModifier)
                    and self.eligible()):
                self.owner.flush()
                self.owner.discard()
                self._tso_at_press = bool(cmds.selectPref(
                    q=True, trackSelectionOrder=True))
                self._ordered_at_press = self._ordered_enabled()
                self.passed = not self.serves(event)  # First: if this fails, the press simply stays Maya's.
                self.press = event.clone()
                return not self.passed
            return False
        if kind in (E.Hide, E.FocusOut, E.WindowDeactivate, E.UngrabMouse, E.Resize):
            self.clear()
        elif (kind == E.MouseMove and event.buttons() == B.LeftButton
              and event.modifiers() == self.press.modifiers()):
            self.move = event.clone()
            if self.box is None:
                w = self.view
                pt = w.mapTo(w.window(),w.rect().topLeft())
                image = w.screen().grabWindow(w.window().winId(),pt.x(),pt.y(),w.width(),w.height())
                if image.isNull() or image.deviceIndependentSize().toSize() != w.size():
                    self.replay('screenshot_unavailable')
                    return True
                self.box = ShellBox(w,image,self.press.position())
            self.box.end = event.position()
            if not self.box.isVisible():
                self.box.show()
            self.box.update()
            return True
        elif kind == E.MouseButtonRelease and event.button()==B.LeftButton:
            if (not self.passed and self.move is None and self.owner.multi
                    and self.press.modifiers() == event.modifiers() == K.NoModifier
                    and self.press.position() == event.position() and self.eligible()
                    and not option('viewFlowDisableMultiClick')
                    and self.native_context(om.MGlobal.getHiliteList().length(), True) is None
                    and ShellLayer.visible(self.view) is None
                    and not cmds.softSelect(q=True,softSelectEnabled=True)):
                tso = bool(cmds.selectPref(q=True, trackSelectionOrder=True))
                if tso == self._tso_at_press and (not tso or (
                        self._ordered_at_press and self._ordered_enabled() and not self._ordered_failed)):
                    hit = self.owner.multi.pick(event)
                    if hit is not None:
                        self.stats = {'plain_click': True}
                        if self._apply_selection(hit,tso):
                            self.owner.multi.clicks += 1
                        return True
            if (self.move and not self.passed and
                    self.press.modifiers() == event.modifiers() == K.NoModifier and
                    (self.move.position()-self.press.position()).manhattanLength()>12):
                tso = bool(cmds.selectPref(q=True, trackSelectionOrder=True))
                reason = None
                if tso != self._tso_at_press:
                    reason = 'tso_changed'
                elif tso and (not self._ordered_at_press or not self._ordered_enabled()):
                    reason = 'ordered_option_off'
                elif tso and self._ordered_failed:
                    reason = 'ordered_latched_off'
                else:
                    selection = self.enclosed()
                    if selection is not None:
                        # Keep the hilite traversal order; Maya's selectCommand
                        # retains prior TSO positions for overlapping components.
                        # Never clear the selection before replacing it.
                        if self._apply_selection(selection, tso):
                            self.fast += 1
                            if tso:
                                self.fast_ordered += 1
                            else:
                                self.fast_unordered += 1
                        return True
                    reason = self._refusal or 'enclosed_refused'
                self.replay(reason or 'native_fallback')
                return False
            self.replay('passed_to_maya' if self.passed else 'not_plain_drag')
        elif kind in (E.MouseMove,E.MouseButtonPress,E.KeyPress,E.KeyRelease,E.Wheel,E.MouseButtonDblClick):
            if kind==E.KeyPress and event.key()==Qt.Key_Escape:
                self.clear()
            else:
                self.replay('gesture_changed')
        return False


class MoveGroup:
    """Whole UV shells of one or many meshes that one drag moves together.

    batch holds the shown meshes joined into one mesh: MultiMeshUV.combine() or ShellMove.joined().
    """
    def __init__(self, batch, xy, lines, borders, meshes, chosen, version, index=None):
        self.batch = batch
        self.xy = xy
        self.lines, self.borders = lines, borders  # UV edges with coordinates, sorted by shell.
        self.meshes = meshes  # [(path, mesh, number of the mesh in batch)]
        self.chosen = chosen  # Mask over the shells of batch; the last one stands for unused UVs.
        self.version = version
        self.index = index  # MultiMeshUV, or None for the index of one mesh.

    def same(self, other):
        import numpy as np
        return (self.batch is other.batch and self.version == other.version
                and [m[2] for m in self.meshes] == [m[2] for m in other.meshes]
                and np.array_equal(self.chosen, other.chosen)
                and (self.xy is other.xy or np.array_equal(self.xy, other.xy)))

    def alive(self):
        return self.index is None or (self.index.ready and self.index.version == self.version)

    def uvs(self):
        import numpy as np
        return np.flatnonzero(self.chosen[self.batch['labels']])

    def centre(self):
        xy = self.xy[self.uvs()]
        return tuple(((xy.min(0)+xy.max(0))*.5).tolist())

    def components(self):
        """Exact UV ranges for one command."""
        import numpy as np
        uvs, first = self.uvs(), self.batch['uv_start']
        mesh = np.searchsorted(first, uvs, side='right')-1
        cut = np.flatnonzero((np.diff(uvs) != 1) | (np.diff(mesh) != 0))
        a, b = np.r_[0, cut+1], np.r_[cut, len(uvs)-1]
        names = {number: path.fullPathName() for path, _, number in self.meshes}
        return ['%s.map[%d:%d]' % (names[m], i, j) for m, i, j in
                zip(mesh[a].tolist(), (uvs[a]-first[mesh[a]]).tolist(), (uvs[b]-first[mesh[a]]).tolist())]

    def restore(self):
        """Put back the coordinates of a command that failed halfway. It has left nothing to undo."""
        import numpy as np
        for _, mesh, number in self.meshes:
            a, b = self.batch['uv_start'][number:number+2]
            if not np.array_equal(self.xy[a:b], uv_points(mesh, np)):
                mesh.setUVs(*(om.MFloatArray(axis) for axis in self.xy[a:b].T.tolist()))


class ShellMove:
    """Hand Maya's Move Tool one whole shell as its UV range, for the length of one drag.

    With faces selected, the first movement looks every face up in a component made of
    thousands of index ranges: 10 s for 160k faces. The same shell as map[a:b] takes 0.1 s.
    Maya still owns the drag and its Undo. Anything unusual keeps the faces: see take().
    """
    OPTION = 'viewWNormalizeSelection'
    MIN_FACES = 5000
    SNAPS = 'grid', 'point', 'curve', 'viewPlane', 'meshCenter', 'pixelCenter'

    def __init__(self, cache=None):
        self.cache = cache
        self.entry = None  # Index of the last mesh: a drag moves shells of one mesh.
        self.saved = None  # (object handle, original selection, temporary component) of the drag.
        self.counts = {}  # Drags per outcome, for diagnostics.
        self.stats = {}
        self.timer = QTimer()
        self.timer.setSingleShot(True)
        self.timer.timeout.connect(self.prepare)
        self.guard = QTimer()
        self.guard.setInterval(250)
        self.guard.timeout.connect(self.released)
        self.selection = om.MEventMessage.addEventCallback('SelectionChanged', self.changed)

    def changed(self, *_):
        if self.saved is None and (self.entry is not None or option(self.OPTION, 1)):
            self.timer.start(300)

    @staticmethod
    def target():
        """[(path, mesh, faces)] when nothing but faces of plain meshes is selected, or the reason."""
        selection = om.MGlobal.getActiveSelectionList()
        found = []
        for i in range(selection.length()):
            try:
                path, obj = selection.getComponent(i)
            except (TypeError, RuntimeError):
                return 'not only mesh faces are selected'
            if obj.apiType() != om.MFn.kMeshPolygonComponent or not path.node().hasFn(om.MFn.kMesh):
                return 'not only mesh faces are selected'
            if path.isInstanced():
                return 'mesh is instanced'
            found.append((path, om.MFnMesh(path), om.MFnSingleIndexedComponent(obj)))
        return found or 'nothing is selected'

    @staticmethod
    def alone():
        """The GPU preview is on and one mesh fills the UV Editor: its own index serves the drag."""
        return bool(option(GPUMove.OPTION)) and om.MGlobal.getHiliteList().length() == 1

    @staticmethod
    def sizes(mesh):
        return mesh.currentUVSetName(), mesh.numUVs(), mesh.numPolygons, mesh.numFaceVertices

    def current(self, path, mesh):
        entry = self.entry
        return (entry is not None and entry['handle'].isValid() and entry['handle'].object() == path.node()
                and entry['sizes'] == self.sizes(mesh))

    @staticmethod
    def assignment(mesh):
        counts, ids = mesh.getAssignedUVs()
        return struct.pack('<%di' % len(counts), *counts), struct.pack('<%di' % len(ids), *ids)

    def prepare(self):
        """Index the selected mesh while Maya is idle. A drag never waits for it."""
        try:
            if not option(self.OPTION, 1):
                self.entry = None
                return
            if self.saved is not None or QApplication.mouseButtons() != B.NoButton:
                self.timer.start(300)
                return
            # Faces picked for modelling never need the index.
            found = self.target() if cmds.selectType(q=True, meshUVShell=True) else ''
            if (isinstance(found, str) or len(found) != 1 or not self.alone() and
                    (found[0][2].isComplete or found[0][2].elementCount < self.MIN_FACES)):
                if self.entry is not None and not self.entry['handle'].isValid():
                    self.entry = None
                return
            path, mesh, _ = found[0]
            if not self.current(path, mesh):
                self.entry = None
                self.entry = self.build(path, mesh)
        except Exception as exc:
            self.entry = None
            om.MGlobal.displayWarning('UVSpeed move index: ' + str(exc))

    def build(self, path, mesh, compact=False):
        import numpy as np
        clock = perf_counter()
        layout = self.cache.read(path, mesh) if self.cache and not compact else None
        raw = layout[:2] if layout is not None else self.assignment(mesh)
        counts, ids = (np.frombuffer(a, np.int32) for a in raw)
        entry = {'handle': om.MObjectHandle(path.node()), 'sizes': self.sizes(mesh), 'raw': raw,
                 'layout': layout, 'faces': None}
        size, labels = mesh.getUvShellsIds()
        labels = int_array(labels)
        # A face without UVs, or one that spans shells, leaves nothing to map: keep Maya's path.
        if len(counts) == mesh.numPolygons and len(ids) == mesh.numFaceVertices and counts.min() > 0:
            faces = labels[ids[counts.cumsum() - counts]]
            if np.array_equal(labels[ids], np.repeat(faces, counts)):
                used = np.unique(ids)
                first, last = np.full(size, len(labels)), np.full(size, -1)
                np.minimum.at(first, labels[used], used)
                np.maximum.at(last, labels[used], used)
                shell = np.full(len(labels), size, np.int32)  # Shell number `size` means unused.
                shell[used] = labels[used]
                entry.update(faces=faces, labels=shell, size=size,
                             first=first, last=last, total=np.bincount(faces, minlength=size+1),
                             whole=np.bincount(labels[used], minlength=size) == last - first + 1)
        self.stats['build_ms'] = round((perf_counter() - clock) * 1000, 1)
        return entry

    def joined(self):
        """The index of one mesh in the form of MultiMeshUV.combine()."""
        import numpy as np
        entry = self.entry
        if 'batch' not in entry:
            counts, ids = (np.frombuffer(a, np.int32) for a in entry['raw'])
            starts = counts.cumsum() - counts
            nxt = np.roll(ids, -1)
            nxt[starts + counts - 1] = ids[starts]
            labels, size = entry['labels'], entry['size']
            pairs, rim = uv_edges(ids, nxt, labels, np)
            entry['batch'] = dict(counts=counts, starts=starts, ids=ids, faces=entry['faces'],
                                  labels=labels, total=entry['total'], pairs=pairs, border_pairs=pairs[rim],
                                  line_shell=shell_starts(labels[pairs[:,0]], size, np),
                                  border_shell=shell_starts(labels[pairs[rim,0]], size, np),
                                  uv_start=np.array([0, len(entry['labels'])]), face_start=np.array([0, len(counts)]))
        return entry['batch']

    def unchanged(self, path, mesh):
        """The UV layout behind the index of one mesh is still the same."""
        layout = self.entry['layout']
        same = (self.cache.read(path, mesh) is layout if layout is not None
                else self.assignment(mesh) == self.entry['raw'])
        if not same:
            self.entry = None
            self.timer.start(300)
        return same

    @staticmethod
    def choose(batch, picked):
        """Mask of the shells made of exactly these [(number of the mesh, faces)], or None."""
        import numpy as np
        first = batch['face_start']
        ids = np.concatenate([np.arange(first[n], first[n+1]) if faces.isComplete
                              else int_array(faces.getElements()) + first[n] for n, faces in picked])
        count = np.bincount(batch['faces'][ids], minlength=len(batch['total']))
        chosen = count > 0
        return chosen if np.array_equal(count[chosen], batch['total'][chosen]) else None

    def gather(self, found, multi):
        """The MoveGroup of target() for the GPU preview, or the reason why Maya has to move it."""
        import numpy as np
        clock = perf_counter()
        hilite = om.MGlobal.getHiliteList()
        if hilite.length() == 1:
            path, mesh, _ = found[0]
            if any(f[0] != path for f in found):
                return 'a selected mesh is not in the UV Editor'
            if mesh.numFaceVertices > 4000000:
                return 'mesh is too large'
            if not self.current(path, mesh):
                if mesh.numFaceVertices > 250000:
                    self.timer.start(300)
                    return 'index not ready'
                self.entry = self.build(path, mesh, compact=True)
            if not self.unchanged(path, mesh):
                return 'UV layout changed'
            if self.entry['faces'] is None:
                return 'some faces have no UVs'
            batch, xy, index, version = self.joined(), uv_points(mesh, np), None, 0
            if not np.isfinite(xy).all():
                return 'invalid UV coordinates'
            lines, borders = (np.take(xy, batch[k], axis=0).reshape(-1, 4) for k in ('pairs', 'border_pairs'))
            numbers = [0]*len(found)
        else:
            reason = multi.problem()
            if reason:
                return reason
            numbers = []
            for path, mesh, _ in found:
                i = next((i for i in multi.numbers.get(om.MObjectHandle(path.node()).hashCode(), ())
                          if multi.items[i].path == path), None)
                if i is None:
                    return 'a selected mesh is not in the UV Editor'
                # The index follows dirty callbacks. What the drag writes to is compared exactly.
                if multi.raw(mesh) != multi.items[i].raw:
                    multi.dirty.add(i)
                numbers.append(i)
            if multi.dirty:
                multi.step_now()
                if not multi.ready:
                    return 'index: ' + multi.last_error
            batch, index, version = multi.batch, multi, multi.version
            xy, lines, borders = batch['xy'], batch['lines'], batch['borders']
        self.stats['verify_ms'] = round((perf_counter() - clock) * 1000, 2)
        chosen = self.choose(batch, [(n, f[2]) for n, f in zip(numbers, found)])
        if chosen is None:
            return 'part of a UV shell is selected'
        meshes = {n: (f[0], f[1], n) for n, f in zip(numbers, found)}
        return MoveGroup(batch, xy, lines, borders, [meshes[n] for n in sorted(meshes)], chosen, version, index)

    @staticmethod
    def pivot():
        """Pivot of Maya's UV Move Tool, or None while the tool has no coordinates."""
        try:
            value = cmds.texMoveContext('texMoveContext', q=True, position=True)
        except RuntimeError:
            return None
        if value and len(value) == 2 and all(math.isfinite(x) for x in value):
            return tuple(value)

    @staticmethod
    def handle_at(view, event, pivot):
        """Part of the W manipulator under the pointer, in the pixels where Maya itself grabs it."""
        bounds = UVPort.bounds(view)
        if not bounds:
            return None
        l, b, r, t = bounds
        u, v = pivot
        x = event.position().x() - (u-l)/(r-l)*view.width()
        # UV Editor Y increases downwards in Qt, and Maya flips it with height - 1 - y.
        y = (t-v)/(t-b)*view.height() - event.position().y() - 1
        # Measured in Maya 2027.3: only the global scale changes the manipulator, by the length of its
        # shafts. A ring of 12 px and tips of 24 x 24 px stay, and everything is grabbed 8 px around.
        shaft, near = 100.0 * cmds.manipOptions(q=True, scale=True)[0], 7.5
        def arrow(along, across):
            """Distance to the arrow, or infinity where it is not grabbed."""
            across = abs(across)
            tip = across - min(12, (shaft+24+near-along)*.5)
            return min(across if 0 < along <= shaft and across <= near else math.inf,
                       max(tip, shaft-along, 0) if shaft-near <= along <= shaft+24+near and tip <= near-1 else math.inf)
        ring = math.hypot(x, y) - 12
        if ring > 0 and math.hypot(max(abs(x)-near, 0), max(abs(y)-near, 0)) > 12:
            ring = math.inf
        # Maya grabs the nearest part. Where two are equally near, it knows better which one it takes.
        (first, axis), (second, _) = sorted(((ring, 'UV'), (arrow(x, y), 'U'), (arrow(y, x), 'V')))[:2]
        if first == math.inf or ring > 0 and second-first < 1:
            return None
        return axis, u, v, shaft

    def context(self, view, panel):
        """Why no drag in this UV Editor can be taken over now, or None."""
        if view.devicePixelRatioF() != 1:
            return 'display scale is not 100%'
        if not cmds.selectMode(q=True, component=True) or not cmds.selectType(q=True, meshUVShell=True):
            return 'not in UV Shell selection mode'
        if not cmds.undoInfo(q=True, state=True):
            return 'Undo is off'
        if cmds.softSelect(q=True, softSelectEnabled=True) or cmds.symmetricModelling(q=True, symmetry=True):
            return 'Soft Selection or symmetry is on'
        if (any(cmds.snapMode(q=True, **{name: True}) for name in self.SNAPS)
                or cmds.xformConstraint(q=True, type=True) != 'none'
                or any(cmds.texMoveContext('texMoveContext', q=True, **{name: True})
                       for name in ('snap', 'tweakMode', 'editPivotMode'))):
            return 'snapping, constraint, tweak or pivot mode is on'
        if isolated(panel, True) or option('textureWindowShaderFacesMode') != 0:
            return 'some faces are hidden'
        return None

    def blocked(self, found):
        """Why one of these meshes needs Maya's own move, or None. All meshes are asked at once."""
        clock = perf_counter()
        names = [path.fullPathName() for path, *_ in found]
        def refuse(reason, i):
            self.stats['mesh'] = names[i]
            return reason
        for i, (path, mesh, *_) in enumerate(found):
            if (len(mesh.getUVSetNames()) != 1 or mesh.isIntermediateObject or mesh.isFromReferencedFile
                    or mesh.isLocked):
                return refuse('mesh has several UV sets, or is referenced or locked', i)
            if mesh.hasAttribute('uvStraightConstraints'):
                return refuse('mesh has ShellShifter guides', i)
        def fed(names):
            return cmds.listConnections([n + a for n in names for a in ('.inMesh', '.uvSet')], s=True, d=False)
        if fed(names):
            return refuse('mesh has construction history', next(i for i, n in enumerate(names) if fed([n])))
        free = cmds.polyPinUV([n + '.map[*]' for n in names], q=True, unpinned=True) or []
        want = ['.map[0:%d]' % (mesh.numUVs()-1) for _, mesh, *_ in found]
        if sorted(want) != sorted(f[f.rfind('.map['):] for f in free):
            self.stats['mesh'] = '%d meshes checked' % len(names)
            return 'mesh has pinned UVs'
        self.stats['meshes_ms'] = round((perf_counter() - clock) * 1000, 2)
        return None

    def swappable(self, found):
        """(path, first, last, faces) of one large shell with consecutive UV ids, or the reason."""
        if len(found) != 1 or found[0][2].isComplete or found[0][2].elementCount < self.MIN_FACES:
            return 'not a large face selection of one mesh'  # Maya looks a complete component up directly.
        path, mesh, faces = found[0]
        if not self.current(path, mesh):
            self.timer.start(300)
            return 'index not ready'
        # ShellShifter tracks the order. Maya joins faces that come back, so only a single pick keeps its order.
        if (cmds.selectPref(q=True, trackSelectionOrder=True)
                and om.MGlobal.getActiveSelectionList(orderedSelectionIfAvailable=True).length() != 1):
            return 'shell was picked in parts and the order is tracked'
        reason = self.blocked(found)
        if reason:
            return reason
        if not self.unchanged(path, mesh):
            return 'UV layout changed'
        entry = self.entry
        chosen = (self.choose(dict(face_start=(0, mesh.numPolygons), faces=entry['faces'], total=entry['total']),
                              [(0, faces)]) if entry['faces'] is not None else None)
        shells = [] if chosen is None else chosen.nonzero()[0]
        if len(shells) != 1 or not entry['whole'][shells[0]]:
            return 'not one whole shell with consecutive UV ids'
        return path, int(entry['first'][shells[0]]), int(entry['last'][shells[0]]), faces.getElements()

    def begin(self, view, panel, event, preview=None):
        """Called for a press that Maya has not seen yet."""
        self.restore()
        if (event.button() not in (B.LeftButton, B.MiddleButton) or event.buttons() != event.button()
                or event.modifiers() != K.NoModifier or not option(self.OPTION, 1)
                or cmds.currentCtx() != 'moveSuperContext'):
            return
        clock = perf_counter()
        self.stats = {}
        try:
            found = self.take(view, panel, event, preview)
        except Exception as exc:
            self.restore()
            found = 'check failed: ' + str(exc)
        self.stats['outcome'] = found
        self.stats['press_ms'] = round((perf_counter() - clock) * 1000, 2)
        self.counts[found] = self.counts.get(found, 0) + 1
        if found == 'gpu':
            return True
        if self.saved is None:
            diagnose('move', **self.stats)

    def take(self, view, panel, event, preview):
        """Start the GPU preview ('gpu') or swap the selection ('used'), or say why Maya moves it alone."""
        # A press beside the manipulator is a selection click: find that out before anything expensive.
        left, pivot, handle = event.button() == B.LeftButton, None, None
        if left:
            if not UVPort.bounds(view):
                return 'UV Editor camera is not readable in this Maya build'
            pivot = self.pivot()
            if pivot is not None:
                handle = self.handle_at(view, event, pivot)
                if handle is None:
                    return 'not on the manipulator'
        reason = self.context(view, panel)
        if reason:
            return reason
        found = self.target()
        if isinstance(found, str):
            return found
        reason = None
        if preview and option(preview.OPTION):
            reason = self.blocked(found)
            if reason:
                return reason
            group = self.gather(found, preview.owner.multi)
            if isinstance(group, str):
                reason = group
            else:
                if left and handle is None:
                    handle = self.handle_at(view, event, group.centre())
                    if handle is None:
                        return 'not on the manipulator'
                reason = preview.begin(event, group, handle)
                if reason is None:
                    self.stats['axis'] = preview.axis
                    return 'gpu'
        if left and handle is None:
            return reason or 'not on the manipulator'
        swap = self.swappable(found)
        if isinstance(swap, str):
            return reason or swap
        self.swap(*swap)
        if reason:
            self.stats['gpu_refusal'] = reason
        return 'used'

    def report(self):
        """What happened to the drags of this session, for the UVSpeed menu."""
        counts = {k: n for k, n in self.counts.items() if k != 'not on the manipulator'}
        total = sum(counts.values())
        lines = ['UVSpeed W: %d of %d drags used the GPU preview' % (counts.pop('gpu', 0), total)]
        lines += ['  %d x %s' % (n, k) for k, n in sorted(counts.items(), key=lambda kv: -kv[1])]
        lines.append('  last: ' + ', '.join('%s=%s' % kv for kv in self.stats.items()))
        return '\n'.join(lines)

    def swap(self, path, first, last, picked):
        # Maya may reuse the live component, so keep a private copy of the faces.
        copy = om.MFnSingleIndexedComponent()
        obj = copy.create(om.MFn.kMeshPolygonComponent)
        copy.addElements(picked)
        original = om.MSelectionList()
        original.add((path, obj))
        moved = om.MSelectionList()
        moved.add('%s.map[%d:%d]' % (path.fullPathName(), first, last))
        part = om.MFnSingleIndexedComponent(moved.getComponent(0)[1])
        if part.componentType != om.MFn.kMeshMapComponent or part.elementCount != last - first + 1:
            raise RuntimeError('unexpected UV component')
        self.saved = om.MObjectHandle(path.node()), original, moved
        om.MGlobal.setActiveSelectionList(moved)  # Not a command: Undo keeps only the move.
        self.guard.start()

    def released(self):
        if QApplication.mouseButtons() == B.NoButton:
            self.restore()

    def restore(self):
        """Bring the faces back unless something else has been selected meanwhile."""
        self.guard.stop()
        if self.saved is None:
            return
        node, original, moved = self.saved
        clock = perf_counter()
        try:
            active = om.MGlobal.getActiveSelectionList()
            if node.isValid() and active.length() == 1:
                path, obj = active.getComponent(0)
                if (path == moved.getDagPath(0) and obj.apiType() == om.MFn.kMeshMapComponent
                        and om.MFnSingleIndexedComponent(obj).isEqual(moved.getComponent(0)[1])):
                    om.MGlobal.setActiveSelectionList(original)
        except RuntimeError as exc:
            om.MGlobal.displayWarning('UVSpeed move selection: ' + str(exc))
        finally:
            self.saved = None
        self.stats['restore_ms'] = round((perf_counter() - clock) * 1000, 1)
        diagnose('move', **self.stats)

    def close(self):
        self.restore()
        if self.selection is not None:  # Maya's exit releases the views, an unload after it does so again.
            om.MMessage.removeCallback(self.selection)
            self.selection = None
        self.timer.stop()
        self.guard.stop()
        self.entry = None


BLIT_VS = """#version 120
attribute vec2 pos;
varying vec2 t;
void main() { t = pos * 0.5 + 0.5; gl_Position = vec4(pos, 0.0, 1.0); }
"""
BLIT_FS = """#version 120
uniform sampler2D tex;
varying vec2 t;
void main() { gl_FragColor = vec4(texture2D(tex, t).rgb, 1.0); }
"""


from PySide6.QtOpenGL import QOpenGLFramebufferObject
from PySide6.QtWidgets import QMenuBar


class MoveAppearance:
    """Cache a color-managed 0-1 image without reading the desktop or touching Maya selection."""
    def __init__(self, owner):
        self.owner = owner
        self.image = None
        self.key = None
        self.job = None
        self.error = ''
        self.stamp = None
        self.palette = None
        self.version = 0
        self.sheet = self.sheet_key = None

    @staticmethod
    def decode(job, path, processor, limit):
        # No Maya, QWidget, or GL calls on this worker. It owns the result until publication.
        try:
            import numpy as np
            from PySide6.QtGui import QImageReader
            reader = QImageReader(path)
            size = reader.size()
            if not size.isValid() or size.width()*size.height()>67108864:
                raise ValueError('image dimensions')
            im = reader.read()
            if im.isNull():
                raise ValueError(reader.errorString())
            if max(im.width(), im.height()) > limit:
                im = im.scaled(limit,limit,Qt.KeepAspectRatio,Qt.SmoothTransformation)
            im = im.convertToFormat(QImage.Format_RGBA8888)
            pixels = np.frombuffer(im.bits(),np.uint8).reshape(im.height(),im.width(),4)
            if processor is not None:
                for row in range(0,im.height(),128):
                    chunk = pixels[row:row+128,:,:3]
                    rgb = np.ascontiguousarray(chunk,np.float32)/255.
                    processor.applyRGB(rgb)
                    chunk[:] = np.clip(rgb*255.+.5,0,255)
            job.append((im,''))
        except Exception as exc:
            job.append((None,str(exc)))

    def query(self, flag):
        return cmds.textureWindow(self.owner.owner.panel,q=True,**{flag:True})

    def source_key(self):
        q = self.query
        if q('displayDistortion') or q('displaySolidMap') or q('displayCheckered'):
            raise ValueError('native shading mode')
        if not q('imageDisplay'):
            return ()
        # ImageUI can still hold image indices from the previous scene during
        # File New/Open. Never ask it to dereference an absent texture.
        files = cmds.ls(type='file')
        if not files:
            # The default material can report a phantom texture with no file node.
            return ()
        count = q('numberOfTextures')
        if count > len(files):
            raise ValueError('unsupported texture source')
        if not count:
            return ()
        n = q('textureNumber')
        if (not 0 <= n < count or not q('numberOfImages')
                or not om.MGlobal.getHiliteList().length()):
            raise ValueError('texture list not ready')
        names = q('textureNames') or []
        if (not 0<=n<len(names) or q('displayStyle') not in ('color','colorWithMask')
                or q('exposure')!=0 or q('gamma')!=1 or q('imageTileRange')!=[0.,0.,1.,1.]
                or q('imageRatio') or any(q('scale'+c)!=1 for c in ('Red','Green','Blue'))):
            raise ValueError('native image mode')
        return (names[n],n,bool(q('cmEnabled')),q('viewTransformName'),bool(q('imageUnfiltered')))

    def update(self):
        try:
            self.warm()
        except Exception as exc:
            self.error = str(exc)

    def warm(self):
        o = self.owner
        if (o.active or not option(o.OPTION) or not o.owner.view.isVisible()
                or not cmds.selectMode(q=True,component=True)
                or not cmds.selectType(q=True,meshUVShell=True)
                or not om.MGlobal.getHiliteList().length()):
            return
        self.refresh_source()
        if (not o.active and option(o.OPTION) and o.owner.view.isVisible()
                and self.key is not None and not self.job and self.sheet is None):
            bounds = UVPort.bounds(o.owner.view)
            if bounds:
                o.bounds,o.size = bounds,o.owner.view.size()
                self.prepare()

    def refresh_source(self):
        o = self.owner
        if o.active or not option(o.OPTION) or not o.owner.view.isVisible():
            return
        try:
            key = self.source_key()
            if self.job:
                stamp, result = self.job
                if not result:
                    return
                self.job = None
                self.image,self.error = result[0]
                self.stamp = stamp
                self.version += 1
                self.sheet = self.sheet_key = None
            if not key:
                self.image = self.stamp = None
                self.key = key
                return
            matches = []
            for node in cmds.ls(type='file') or ():
                path = cmds.getAttr(node+'.fileTextureName')
                if path and os.path.basename(path).casefold()==os.path.basename(key[0]).casefold():
                    matches.append((node,path))
            if len(matches)!=1:
                raise ValueError('unresolved texture')
            node,path = matches[0]
            if not os.path.isabs(path):
                path = cmds.workspace(expandName=path)
            if not os.path.isfile(path) or cmds.getAttr(node+'.useFrameExtension') or cmds.getAttr(node+'.uvTilingMode'):
                raise ValueError('native texture source')
            space = cmds.getAttr(node+'.colorSpace')
            stamp = (key,path,os.stat(path).st_mtime_ns,space,cmds.colorManagementPrefs(q=True,cmEnabled=True))
            self.key = key
            if stamp == self.stamp:
                return
            processor = None
            if key[2] and stamp[-1]:
                import PyOpenColorIO as ocio
                display = cmds.colorManagementPrefs(q=True,displayName=True)
                cfg = ocio.GetCurrentConfig()
                view = next(v for v in cfg.getViews(display) if key[3] in (v,v+' ('+display+')'))
                processor = cfg.getProcessor(space,display,view,ocio.TRANSFORM_DIR_FORWARD).getDefaultCPUProcessor()
            result = []
            self.error = ''
            threading.Thread(target=MoveAppearance.decode,args=(result,path,processor,4096),
                             name='UVSpeed texture',daemon=True).start()
            self.job = stamp,result
        except Exception as exc:
            self.key = None
            self.error = str(exc)

    def prepare(self):
        from PySide6.QtGui import QColor,QFont
        o = self.owner
        q = self.query
        try:
            if self.job and self.job[1]:
                self.refresh_source()  # Decoded since the last scan.
            key = self.source_key()
            if key and (key!=self.key or self.job or self.image is None or not self.stamp
                        or self.stamp[0]!=key or self.stamp[-1]!=cmds.colorManagementPrefs(q=True,cmEnabled=True)):
                return False
            wire = tuple(q('wireframeComponentColor')[:3])
            border = tuple(q('textureBorderColor')[:3])
            palette = (wire,border,q('cmEnabled'),q('viewTransformName'),cmds.colorManagementPrefs(q=True,cmEnabled=True))
            if self.palette != palette:
                self.wire,self.border = wire,border
                if palette[2] and palette[4]:
                    import PyOpenColorIO as ocio
                    cfg = ocio.GetCurrentConfig()
                    display = cmds.colorManagementPrefs(q=True,displayName=True)
                    view = next(v for v in cfg.getViews(display) if palette[3] in (v,v+' ('+display+')'))
                    src = cmds.colorManagementPrefs(q=True,renderingSpaceName=True)
                    cpu = cfg.getProcessor(src,display,view,ocio.TRANSFORM_DIR_FORWARD).getDefaultCPUProcessor()
                    self.wire,self.border = [tuple(cpu.applyRGB(list(c))) for c in (wire,border)]
                self.palette = palette
            self.width = max(1,min(8,q('textureBorderWidth'))) if q('displayTextureBorder') else 0
            flags = {k:q(k) for k in ('toggle','spacing','divisions','displayAxes','displayGridLines',
                      'displayDivisionLines','displayLabels','gridLinesColor','tileLinesColor','gridNumbersColor',
                      'subdivisionLinesColor','imageDim','displayUVStatisticsHUD','displayUVPositionHUD')}
            bg = cmds.displayRGBColor('background',q=True)[:3]
            w,h = o.size.width(),o.size.height()
            l,b,r,t = o.bounds
            self.hud = flags['displayUVStatisticsHUD'] or flags['displayUVPositionHUD']
            cache = (key,self.version,w,h,o.bounds,flags,bg)
            if self.sheet_key == cache:
                return True
            if w*h>16000000:
                return False
            image = QImage(w,h,QImage.Format_RGBA8888)
            color = lambda rgb: QColor.fromRgbF(*rgb[:3])
            image.fill(color(bg))
            p = QPainter(image)
            try:
                sx,sy = w/(r-l),h/(t-b)
                x0,y0 = -l*sx,t*sy
                if flags['toggle']:
                    p.setFont(QFont('Arial',7))
                    div = max(1,flags['divisions']) if flags['displayDivisionLines'] else 1
                    step = flags['spacing']/div
                    if step>0 and max(r-l,t-b)/step<1200:
                        for horiz,lo,hi in ((False,l,r),(True,b,t)):
                            for i in range(math.ceil(lo/step),math.floor(hi/step)+1):
                                if (i==0 and not flags['displayAxes']) or (i and not flags['displayGridLines']):
                                    continue
                                n = i*step
                                coord = math.floor(y0-n*sy if horiz else x0+n*sx)
                                rgb = 'tileLinesColor' if abs(n-round(n))<1e-6 else 'subdivisionLinesColor' if i%div else 'gridLinesColor'
                                p.setPen(color(flags[rgb]))
                                if horiz:
                                    p.drawLine(0,coord,w,coord)
                                else:
                                    p.drawLine(coord,0,coord,h)
                                if i and not i%div and flags['displayLabels'] and step*div*sx>26:
                                    p.setPen(color(flags['gridNumbersColor']))
                                    p.drawText(round(x0)+2 if horiz else coord+1,coord-1 if horiz else round(y0)-2,'%g'%n)
                if key:
                    p.setRenderHint(QPainter.SmoothPixmapTransform,not key[4])
                    if flags['imageDim']:
                        p.setOpacity(.5)
                    p.drawImage(QRectF(x0,y0-sy,sx,sy),self.image)
                    p.setOpacity(1.)
                    if flags['toggle'] and flags['displayGridLines']:
                        p.setPen(color(flags['tileLinesColor']))
                        p.drawRect(QRectF(x0,y0-sy,sx,sy))
            finally:
                p.end()
            self.sheet = image.mirrored(False,True)
            self.sheet_key = cache
            self.error = ''
            return True
        except Exception as exc:
            self.error = str(exc)
            return False


class MoveBuffer(QOpenGLWindow):
    """One static background per gesture. Redraw only the translated UV shells."""
    def __init__(self, owner):
        super().__init__()
        fmt = QSurfaceFormat()
        fmt.setVersion(2, 1)
        fmt.setSwapInterval(0)
        self.setFormat(fmt)
        self.setFlag(Qt.WindowTransparentForInput)
        self.owner = owner
        self.failed = False
        self.fbo = self.program = self.blit = self.vbo = None
        self.sheet = self.texture = None
        self.generation = -1

    def fail(self, error):
        self.failed = True
        om.MGlobal.displayWarning('UVSpeed GPU Move: ' + str(error))
        QTimer.singleShot(0, self.owner.cancel)

    def initializeGL(self):
        def shader(vs, fs):
            p = QOpenGLShaderProgram(self)
            if (not p.addShaderFromSourceCode(QOpenGLShader.Vertex, vs)
                    or not p.addShaderFromSourceCode(QOpenGLShader.Fragment, fs)
                    or not p.link()):
                raise RuntimeError(p.log())
            return p
        try:
            self.program = shader("""#version 120
                attribute vec2 pos;
                uniform vec4 camera;
                uniform vec4 shift;
                void main(){gl_Position=vec4((pos+shift.xy-camera.xy)*camera.zw-1.,0.,1.);}
                """, """#version 120
                uniform vec4 tint;
                void main(){
                    if(tint.a<0.99 && (mod(floor(gl_FragCoord.x),2.)+mod(floor(gl_FragCoord.y),2.))>0.) discard;
                    gl_FragColor=tint;
                }
                """)
            self.blit = shader(BLIT_VS, BLIT_FS)
            self.sheet = self.texture = None
            self.vbo = QOpenGLBuffer()
            if not self.vbo.create():
                raise RuntimeError('Move VBO')
            self.generation = -1
            self.fbo = None
        except Exception as exc:
            self.fail(exc)

    def paintGL(self):
        o = self.owner
        if self.failed or not o.active:
            return
        try:
            gl = self.context().functions()
            w, h = o.size.width(), o.size.height()
            gl.glViewport(0, 0, w, h)
            gl.glDisable(0x0B71)  # depth
            gl.glDisable(0x0BE2)  # blending
            if not self.vbo.bind():
                raise RuntimeError('Move VBO bind')
            p = self.program

            def bind(program):
                if not program.bind():
                    raise RuntimeError(program.log())
                program.enableAttributeArray('pos')
                program.setAttributeBuffer('pos', 0x1406, 0, 2, 8)

            def draw(name, mode, tint, alpha=1.):
                start, n = o.ranges[name]
                if n:
                    p.setUniformValue('tint', QVector4D(*tint, alpha))
                    gl.glDrawArrays(mode, start, n)

            if self.generation != o.generation:
                clock = perf_counter()
                self.vbo.allocate(o.data, len(o.data))
                if self.vbo.size() != len(o.data):
                    raise RuntimeError('Move GPU upload')
                if not self.fbo or self.fbo.width() != w or self.fbo.height() != h:
                    self.fbo = QOpenGLFramebufferObject(w, h)
                if not self.fbo.isValid() or not self.fbo.bind():
                    raise RuntimeError('Move background framebuffer')
                try:
                    from PySide6.QtOpenGL import QOpenGLTexture
                    look = o.look
                    if self.sheet is not look.sheet:
                        if self.texture:
                            self.texture.destroy()
                        self.texture = QOpenGLTexture(look.sheet,QOpenGLTexture.DontGenerateMipMaps)
                        if not self.texture.isCreated():
                            raise RuntimeError('UV texture upload')
                        self.texture.setMinMagFilters(QOpenGLTexture.Nearest,QOpenGLTexture.Nearest)
                        self.sheet = look.sheet
                    bind(self.blit)
                    self.blit.setUniformValue(self.blit.uniformLocation('tex'),0)
                    self.texture.bind(0)
                    gl.glDrawArrays(4,0,6)
                    self.texture.release()
                    self.blit.disableAttributeArray('pos')
                    self.blit.release()
                    bind(p)
                    p.setUniformValue('camera', o.camera)
                    p.setUniformValue('shift', QVector4D(0,0,0,0))
                    draw('background',1,look.wire)
                    if look.width:
                        gl.glLineWidth(float(look.width))
                        draw('borders',1,look.border)
                        gl.glLineWidth(1.)
                    p.disableAttributeArray('pos')
                    p.release()
                finally:
                    self.fbo.release()
                self.generation = o.generation
                o.upload = round((perf_counter()-clock)*1000, 2)
            gl.glViewport(0,self.height()-h,w,h)
            bind(self.blit)
            self.blit.setUniformValue(self.blit.uniformLocation('tex'), 0)
            gl.glActiveTexture(0x84C0)
            gl.glBindTexture(0x0DE1, self.fbo.texture())
            gl.glDrawArrays(4, 0, 6)
            gl.glBindTexture(0x0DE1, 0)
            self.blit.disableAttributeArray('pos')
            self.blit.release()
            bind(p)
            p.setUniformValue('shift', QVector4D(*o.delta, 0, 0))
            gl.glEnable(0x0BE2)
            gl.glBlendFunc(0x0302,0x0303)
            draw('fill',4,(1.,.62,.28),.75)
            gl.glDisable(0x0BE2)
            draw('lines',1,(1.,.62,.22))
            if o.look.width:
                gl.glLineWidth(float(o.look.width))
                draw('outline',1,(.90,.68,.47))
                gl.glLineWidth(1.)
            if o.grip:
                yellow = (1.,.9,.08)
                for axis, color in (('U',(1.,.12,.08)), ('V',(.2,1.,.05))):
                    draw(axis, 4, yellow if o.axis == axis else color)
                draw('ring', 2, yellow if o.axis == 'UV' else (1.,1.,1.))
            p.disableAttributeArray('pos')
            p.release()
            self.vbo.release()
            o.frames.append(perf_counter())
        except Exception as exc:
            self.fail(exc)


class GPUMove(QObject):
    """Free W translation via MMB or the centre, constrained via LMB on U/V."""
    OPTION = 'viewWGPUDrag'

    def __init__(self, owner):
        super().__init__(owner)
        self.owner = owner
        self.window = self.menu = None
        self.look = MoveAppearance(self)
        self.active = False
        self.generation = 0
        self.watch = None
        self.frames = []
        self.group = self.data = None
        self.upload = self.moved = None
        self.last = {}

    def attach_menu(self):
        if self.menu and shiboken6.isValid(self.menu):
            return
        view = self.owner.view
        bar = view.window().findChild(QMenuBar, self.owner.panel)
        if not bar or not bar.isVisible():
            return
        self.menu = bar.addMenu('UVSpeed')
        action = self.menu.addAction('GPU Move Preview (W)')
        action.setCheckable(True)
        action.setToolTip('Drag the centre or U/V arrows with LMB. MMB moves freely. Esc cancels.')
        action.setChecked(bool(option(self.OPTION)))
        self.menu.aboutToShow.connect(self.sync_menu)
        action.triggered.connect(self.toggle)
        status = self.menu.addAction('Print W Move Status')
        status.setToolTip('How many drags used the GPU preview, why others did not, and the timings of the last one.')
        status.triggered.connect(lambda *_: om.MGlobal.displayInfo(self.owner.mover.report()))

    def sync_menu(self):
        self.menu.actions()[0].setChecked(bool(option(self.OPTION)))

    def toggle(self, enabled):
        cmds.optionVar(iv=(self.OPTION, int(enabled)))
        self.owner.mover.changed()
        self.look.update()
        if not enabled:
            self.look = MoveAppearance(self)
            if self.window and shiboken6.isValid(self.window):
                self.window.deleteLater()
                self.window = None

    def geometry(self, group):
        """Split the joined mesh into a static background and the moving shells. Once per drag."""
        import numpy as np
        batch, xy, chosen = group.batch, group.xy, group.chosen
        l,b,r,t = self.bounds
        lines, still = split_shells(group.lines, batch['line_shell'], chosen, np)
        outline, borders = split_shells(group.borders, batch['border_shell'], chosen, np)
        parts = [('quad', [np.array([[-1,-1],[1,-1],[-1,1],[1,-1],[1,1],[-1,1]],np.float32)]),
                 ('background', still), ('borders', borders), ('outline', outline), ('lines', lines)]
        # Only fill simple triangles and convex quads; show other polygons as outlines.
        faces, counts, starts, ids = chosen[batch['faces']], batch['counts'], batch['starts'], batch['ids']
        tri = starts[faces & (counts==3)]
        fill = xy[ids[(tri[:,None]+np.arange(3)).ravel()]]
        quad = starts[faces & (counts==4)]
        if len(quad):
            q = xy[ids[quad[:,None]+np.arange(4)]]
            v = np.roll(q,-1,axis=1)-q
            v2 = np.roll(v,-1,axis=1)
            z = v[:,:,0]*v2[:,:,1]-v[:,:,1]*v2[:,:,0]
            q = q[(z.min(1)>0)|(z.max(1)<0)]
            fill = np.concatenate((fill,q[:,[0,1,2,0,2,3]].reshape(-1,2)))
        parts.append(('fill',[fill]))
        if self.grip:
            # Attach the glyph to the same UV transform as the shell. No per-frame upload.
            _, pu, pv, length = self.grip
            unit = np.array([(r-l)/self.size.width(), (t-b)/self.size.height()])
            def glyph(name, pixels):
                parts.append((name, [(pixels*unit+(pu,pv)).astype(np.float32)]))
            arrow = np.array([(12,-1),(length,-1),(12,1),(12,1),(length,-1),(length,1),
                              (length,-12),(length+24,0),(length,12)])
            glyph('U', arrow)
            glyph('V', arrow[:,::-1])
            angles = np.arange(48)*math.tau/48
            glyph('ring', 12*np.column_stack((np.cos(angles),np.sin(angles))))
        self.ranges = {}
        start = 0
        for name, pieces in parts:
            count = sum(p.size for p in pieces)//2
            self.ranges[name] = start, count
            start += count
        self.data = b''.join(memoryview(np.ascontiguousarray(p)).cast('B') for _, pieces in parts for p in pieces if p.size)

    def begin(self, event, group, handle=None):
        """Start the preview of a MoveGroup. None on success, or the reason."""
        if self.active:
            return 'another drag is active'
        view = self.owner.view
        try:
            if ShellLayer.visible(view) is not None:
                return 'ShellShifter layers are visible'
            if self.window and shiboken6.isValid(self.window) and self.window.failed:
                return 'OpenGL preview failed earlier'
            self.bounds = UVPort.bounds(view)
            if not self.bounds:
                return 'UV Editor camera is not readable in this Maya build'
            self.size = view.size()
            self.button = event.button()
            self.grip = handle
            self.axis = handle[0] if handle else 'UV'
            l,b,r,t = self.bounds
            self.camera = QVector4D(l,b,2/(r-l),2/(t-b))
            stats, clock = self.owner.mover.stats, perf_counter()
            if not self.look.prepare():
                return 'UV Editor picture: ' + (self.look.error or 'the texture is still loading')
            stats['look_ms'], clock = round((perf_counter()-clock)*1000,2), perf_counter()
            self.geometry(group)
            stats['geometry_ms'] = round((perf_counter()-clock)*1000,2)
            if self.window is None or not shiboken6.isValid(self.window):
                view.winId()
                if not view.windowHandle():
                    raise RuntimeError('Missing viewport handle')
                self.window = MoveBuffer(self)
                self.window.setParent(view.windowHandle())
            # Leave the native statistics strip uncovered when below the UV content.
            rect = view.rect()
            if (self.look.hud and b < -20*(t-b)/rect.height()
                    and group.xy[:,1].min()>=0 and (not self.grip or self.grip[2]>=0)):
                rect.adjust(0,0,0,-18)
            self.window.setGeometry(rect)
            self.group = group
            self.origin = QPointF(event.position())
            self.delta = (0.,0.)
            self.generation += 1
            self.frames = []
            self.upload = self.moved = None
            self.started = perf_counter()
            self.watch = om.MEventMessage.addEventCallback('SelectionChanged',self.cancel)
            self.active = True
            QApplication.instance().installEventFilter(self)
            stats.update(shells=int(group.chosen.sum()), meshes=len(group.meshes))
            return None
        except Exception as exc:
            self.cancel()
            om.MGlobal.displayWarning('UVSpeed GPU Move unavailable: '+str(exc))
            return 'preview failed: ' + str(exc)

    def offset(self, event):
        pos = event.position() - self.origin
        l,b,r,t = self.bounds
        du = 0. if self.axis == 'V' else pos.x() * (r-l)/self.size.width()
        dv = 0. if self.axis == 'U' else -pos.y() * (t-b)/self.size.height()
        return du, dv

    def valid(self):
        view = self.owner.view
        return (self.active and self.window and shiboken6.isValid(self.window)
                and not self.window.failed and view.isVisible() and view.size() == self.size
                and UVPort.bounds(view) == self.bounds and self.group.alive())

    def finish(self, event):
        clock = perf_counter()
        du, dv = self.offset(event)
        if not (du or dv):
            return self.cancel('no movement')
        if not self.valid():
            return self.cancel('the view changed')
        # Check the original meshes again before the only write. A callback, script,
        # Undo or panel change during preview must never redirect the operation.
        mover, group = self.owner.mover, self.group
        press = dict(mover.stats)
        reason = mover.context(self.owner.view, self.owner.panel)
        if not reason and cmds.currentCtx() != 'moveSuperContext':
            reason = 'the tool changed'
        if not reason and ShellLayer.visible(self.owner.view) is not None:
            reason = 'ShellShifter layers are visible'
        if not reason:
            found = mover.target()
            reason = found if isinstance(found, str) else mover.blocked(found)
        if not reason:
            again = mover.gather(found, self.owner.multi)
            reason = again if isinstance(again, str) else None if again.same(group) else 'the shells changed'
        mover.stats = press  # The checks above have timed themselves again.
        if reason or not self.valid():
            return self.cancel(reason or 'the view changed')
        comp = group.components()
        checked = perf_counter()
        self.stop()
        try:
            cmds.polyEditUV(comp, relative=True, u=du, v=dv)  # One command, one Undo for all meshes.
        except Exception:
            group.restore()
            raise
        done = perf_counter()
        self.last.update(committed=True, delta=(du,dv), ranges=len(comp),
                         recheck_ms=round((checked-clock)*1000,2), commit_ms=round((done-checked)*1000,2))
        mover.stats.update(self.last)
        diagnose('gpu_move', **mover.stats)
        self.owner.multi.schedule()  # Read the moved meshes again now, not at the next press.

    def eventFilter(self, target, event):
        # Maya routes shortcuts to the editor window before the GL widget.
        if self.active:
            kind = event.type()
            if kind in (E.ShortcutOverride, E.KeyPress) and event.key() == Qt.Key_Escape:
                event.accept()
                if kind == E.KeyPress:
                    self.cancel('Esc')
                return True
            if kind in (E.KeyPress, E.ApplicationDeactivate):
                self.cancel()
        return False

    def handle(self, event):
        kind = event.type()
        try:
            if kind == E.MouseMove:
                if event.buttons() != self.button or event.modifiers() or not self.valid():
                    self.cancel()
                else:
                    self.delta = self.offset(event)
                    if self.moved is None and any(self.delta):
                        self.moved = perf_counter()
                    if not self.window.isVisible() and any(self.delta):
                        self.window.show()
                    self.window.update()
                return True
            if kind == E.MouseButtonRelease:
                if event.button() == self.button and not event.modifiers():
                    self.finish(event)
                else:
                    self.cancel()
                return True
            if kind in (E.MouseButtonPress, E.MouseButtonDblClick, E.Wheel, E.KeyPress,
                        E.Hide, E.FocusOut, E.Resize, E.WindowDeactivate, E.UngrabMouse, E.ContextMenu):
                self.cancel()
                return kind == E.MouseButtonPress or (kind == E.KeyPress and event.key() == Qt.Key_Escape)
        except Exception as exc:
            self.cancel()
            om.MGlobal.displayWarning('UVSpeed GPU Move: '+str(exc))
            return True
        return False

    def stop(self):
        """Take the preview down. Nothing has been written to Maya yet."""
        if self.active:
            QApplication.instance().removeEventFilter(self)
            self.last = dict(committed=False, frames=len(self.frames),
                             elapsed_ms=round((perf_counter()-self.started)*1000,2))
            if self.frames and self.moved is not None:
                gaps = sorted(b-a for a,b in zip(self.frames,self.frames[1:]))
                self.last.update(upload_ms=self.upload, first_frame_ms=round((self.frames[0]-self.moved)*1000,2))
                if gaps:
                    self.last.update(frame_median_ms=round(gaps[len(gaps)//2]*1000,2),
                                     frame_p95_ms=round(gaps[math.ceil(len(gaps)*.95)-1]*1000,2))
        self.active = False
        if self.watch is not None:
            om.MMessage.removeCallback(self.watch)
            self.watch = None
        if self.window and shiboken6.isValid(self.window):
            self.window.hide()
        self.group = self.data = None

    def cancel(self, reason=''):
        active = self.active
        self.stop()
        if active:
            self.last['cancelled'] = reason if isinstance(reason, str) and reason else 'interrupted'
            self.owner.mover.stats.update(self.last)
            diagnose('gpu_move', **self.owner.mover.stats)

    def close(self):
        self.cancel()
        for obj in (self.window, self.menu):
            if obj and shiboken6.isValid(obj):
                obj.deleteLater()
        self.window = self.menu = None


class ViewInput(QObject):
    def __init__(self, view, uv, panel='', mover=None):
        super().__init__()
        self.view = view
        self.panel = panel
        # PySide invalidates child wrappers if their parent wrappers are collected.
        self.parents = []
        parent = view.parentWidget()
        while parent is not None:
            self.parents.append(parent)
            parent = parent.parentWidget()
        self.uv = uv
        self.marquee = ShellMarquee(self) if uv else None
        self.gpu = GPUView(view, panel) if uv else None
        self.mover = mover if uv else None
        self.gpu_move = GPUMove(self) if self.mover else None
        self.multi = MultiMeshUV(self) if self.mover else None
        self.preview = None
        self.drag = B.NoButton
        self.pending = None
        self.sending = False
        self.next_frame = 0.0
        self.timer = QTimer(self)
        self.timer.setSingleShot(True)
        self.timer.setTimerType(Qt.TimerType.PreciseTimer)
        self.timer.timeout.connect(self.flush)
        view.installEventFilter(self)
        self.yield_input()

    def yield_input(self):
        """Dragging a group square starts before the marquee, so ShellShifter's filter runs first."""
        widget = ShellLayer.find(self.view) if self.uv else None
        if widget is not None:
            self.view.installEventFilter(widget)

    def clear_preview(self):
        overlay, self.preview = self.preview, None
        if overlay is not None and shiboken6.isValid(overlay):
            overlay.hide()
            overlay.deleteLater()
            if overlay.layer:
                overlay.layer.give_back()

    def start_preview(self, event):
        view = self.view
        if (not self.uv or self.drag not in (B.MiddleButton, B.RightButton)
                or not view.isVisible() or view.width() < 100 or view.height() < 100):
            return
        try:
            if om.MGlobal.getActiveSelectionList().length() < UVPreview.MIN_ITEMS:
                return
            option = UVPreview.DISABLE_OPTION
            if cmds.optionVar(exists=option) and cmds.optionVar(q=option):
                return
            layer = ShellLayer.visible(view)
            if layer is False:
                return
            try:
                if self.gpu.begin(event, layer):
                    # ShellShifter must not follow a camera that has not moved yet.
                    view.installEventFilter(self)
                    return
            except Exception as exc:
                om.MGlobal.displayWarning('UVSpeed GPU: ' + str(exc))
                self.gpu.cancel()
            window = view.window()
            point = view.mapTo(window, view.rect().topLeft())
            image = view.screen().grabWindow(window.winId(), point.x(), point.y(),
                                             view.width(), view.height())
            if (image.isNull() or image.devicePixelRatio() != view.devicePixelRatioF()
                    or image.deviceIndependentSize().toSize() != view.size()):
                return
            self.preview = UVPreview(view, image, event.position(), self.drag, layer)
            view.installEventFilter(self)
        except RuntimeError:
            self.clear_preview()

    def close(self):
        if self.gpu_move:
            self.multi.clear()
            self.gpu_move.close()
        self.discard()
        if self.marquee:
            self.marquee.clear()
            self.marquee.index.clear()
        if self.gpu:
            self.gpu.close()
        # Collecting these Maya widget wrappers in one cycle crashes Qt6Widgets.
        self.parents.clear()
        self.view = None

    def discard(self):
        if self.gpu and self.gpu.active:
            self.gpu.cancel()
        self.clear_preview()
        self.timer.stop()
        self.pending = None
        self.drag = B.NoButton
        self.next_frame = 0.0

    def flush(self):
        self.timer.stop()
        event, self.pending = self.pending, None
        if event is None or not shiboken6.isValid(self.view) or not self.view.isVisible():
            return
        self.next_frame = perf_counter() + 0.008
        self.sending = True
        try:
            QApplication.sendEvent(self.view, event)
        finally:
            self.sending = False

    def eventFilter(self, view, event):
        if self.sending:
            return False
        kind = event.type()
        if self.gpu_move and self.gpu_move.active:
            return self.gpu_move.handle(event)
        if self.gpu and self.gpu.held:
            if kind in (E.Paint, E.MouseMove, E.MouseButtonPress):
                self.gpu.check_camera()
            if self.gpu.held:
                if kind == E.MouseMove and event.buttons() == B.NoButton:
                    # Hover picking is not visible through the retained UV layer.
                    return True
                if (kind in (E.Resize, E.Hide, E.FocusOut, E.WindowDeactivate,
                             E.Wheel, E.MouseButtonDblClick, E.ContextMenu)
                        or (kind == E.KeyPress and event.key() != Qt.Key_Alt)
                        or (kind == E.MouseButtonPress and not
                            (event.modifiers() == K.AltModifier and event.button() in
                             (B.MiddleButton, B.RightButton)))):
                    self.gpu.cancel()
        if self.marquee and not self.gpu.active:
            try:
                if self.marquee.handle(event):
                    return True
            except Exception as exc:
                if self.marquee._mutation_started:
                    self.marquee._ordered_failed = True
                    self.marquee._note_native('post_select_exception')
                    try:
                        self.marquee.clear()
                    except Exception:
                        self.marquee.press = self.marquee.move = self.marquee.box = None
                        self.marquee._mutation_started = False
                    om.MGlobal.displayWarning(
                        'UVSpeed marquee after selection: ' + str(exc))
                    return True
                if self.marquee.press is not None:
                    self.marquee.replay('handler_exception')
                om.MGlobal.displayWarning('UVSpeed marquee: ' + str(exc))
        if self.gpu and self.gpu.active:
            if kind == E.MouseMove:
                if event.buttons() == self.drag:
                    self.gpu.move(event)
                else:
                    self.discard()
                return True
            if kind == E.KeyRelease and event.key() == Qt.Key_Alt:
                return False
            if kind == E.MouseButtonRelease:
                self.gpu.finish()
                self.discard()
                return True
            if kind in (E.Resize, E.Hide, E.FocusOut, E.WindowDeactivate, E.UngrabMouse,
                        E.KeyPress, E.MouseButtonPress, E.Wheel):
                self.discard()
        if kind == E.KeyPress and self.preview is not None and event.key() == Qt.Key_Escape:
            self.discard()
            return False
        if kind == E.MouseMove:
            buttons, mods = event.buttons(), event.modifiers()
            navigating = self.drag != B.NoButton and buttons == self.drag and mods == K.AltModifier
            hover = self.uv and buttons == B.NoButton and mods == K.NoModifier
            if not (navigating or hover):
                self.discard()
                return False
            if self.preview is not None and navigating:
                self.pending = self.preview.advance(event)
                return True
            now = perf_counter()
            # First movement is immediate. Deliver the latest sample of a burst before release.
            if not self.timer.isActive() and now >= self.next_frame:
                self.next_frame = now + 0.008
                self.timer.start(8)
                return False
            self.pending = event.clone()
            if not self.timer.isActive():
                self.timer.start(max(0, round((self.next_frame-now)*1000)))
            return True
        if kind in (E.MouseButtonPress, E.MouseButtonRelease, E.MouseButtonDblClick,
                    E.KeyPress, E.KeyRelease, E.Wheel):
            self.flush()  # Maya draws the new camera behind the preview.
            self.clear_preview()
            self.discard()
            if self.mover:
                if kind == E.MouseButtonPress:
                    if self.mover.begin(view, self.panel, event, self.gpu_move):
                        return True
                elif kind == E.MouseButtonRelease and self.mover.saved:
                    QTimer.singleShot(0, self.mover.released)  # After Maya has finished the move.
            if (kind == E.MouseButtonPress and event.modifiers() == K.AltModifier
                    and event.buttons() == event.button() and event.button() in
                    (B.LeftButton, B.MiddleButton, B.RightButton)):
                self.drag = event.button()
                self.start_preview(event)
                if self.gpu and self.gpu.active:
                    return True
                if self.gpu and self.gpu.held:
                    self.gpu.cancel()
        elif kind in (E.Hide, E.FocusOut, E.WindowDeactivate, E.UngrabMouse) or (
                kind == E.Resize and self.preview is not None):
            self.discard()
        elif kind == E.Leave and self.drag == B.NoButton:
            self.discard()
        return False


class PopupMeshes(om.MPxCommand):
    """Return true only when both lists are unambiguously plain polygon meshes."""
    command = 'viewFlowPopupMeshes'

    @staticmethod
    def mesh_only():
        import ufe
        # UFE path strings returned by ls -ufe may also be regular Maya items.
        # Any foreign or composite path requires the original classifier.
        for item in ufe.GlobalSelection.get():
            if item.path().nbSegments() != 1 or item.nodeType() not in ('mesh', 'transform'):
                return False
        seen = False
        for items in (om.MGlobal.getActiveSelectionList(), om.MGlobal.getHiliteList()):
            for i in range(items.length()):
                path = items.getDagPath(i)
                node = path.node()
                if node.hasFn(om.MFn.kTransform):
                    if path.childCount() != 1 or path.numberOfShapesDirectlyBelow() != 1:
                        return False
                    path.extendToShape()
                if path.isInstanced() or not path.node().hasFn(om.MFn.kMesh):
                    return False
                seen = True
        return seen

    def doIt(self, args):
        ok = False
        try:
            flag = 'viewFlowRmbFastPopup'
            if not cmds.optionVar(exists=flag) or cmds.optionVar(q=flag):
                ok = self.mesh_only()
        except Exception:
            pass
        self.setResult([int(ok)])


class UVPopup:
    """Narrow in-memory edit of the stock UV popup's type query only."""
    name = 'textureWindowUpdatePopup'
    digest = '3ef57f595806bffa077c95a6b88fc9a7e9e40ba4f187182bde6829c36a6d7812'

    def __init__(self):
        self.original = None
        self.checked = False

    def install(self):
        if self.checked:
            return
        from maya import mel
        from pathlib import Path
        import os, hashlib
        path = Path(os.environ['MAYA_LOCATION']) / 'scripts/others/texturePanelMenus.mel'
        source = mel.eval('whatIs "' + self.name + '"')
        if source == 'Unknown':
            return
        self.checked = True
        if not (source.replace(chr(92), '/').lower().endswith(path.as_posix().lower())
                or source == getattr(mel, '_vfPopupRestored', None)):
            return
        if hashlib.sha256(path.read_bytes()).hexdigest() != self.digest:
            return
        body = path.read_text(encoding='utf8').split('global proc toggleUVToolkit()',1)[0]
        body = body[body.index('global proc '+self.name+'('):].strip()
        call = 'txtWndSelectedTypes( $selectedTypes );'
        if body.count(call) != 1:
            return
        replacement = ('int $vfMesh[] = {0}; '
                       'if ($editorCmd == "textureWindow" && $popupMenu == ($editor+"popupMenus")'
                       ' && `exists "viewFlowPopupMeshes"`) $vfMesh = `viewFlowPopupMeshes`; '
                       'if ($vfMesh[0])'
                       ' { $selectedTypes[0]=1; $selectedTypes[1]=0; $selectedTypes[2]=0; }'
                       ' else { ' + call + ' }')
        mel.eval(body.replace(call, replacement))
        self.original = body
        self.marker = mel.eval('whatIs "' + self.name + '"')

    def close(self):
        from maya import mel
        if self.original and mel.eval('whatIs "' + self.name + '"') == self.marker:
            mel.eval(self.original)
            mel._vfPopupRestored = mel.eval('whatIs "' + self.name + '"')
        self.original = None



class Updates:
    """Offers new GitHub releases; an installed one takes effect at the next Maya start."""
    repo = 'skazochnik3d/UVSpeed'
    period = 4 * 60 * 60 * 1000

    def __init__(self):
        self.closed = False
        self.release = None
        self.box = None
        self.seen = self.key(VERSION)
        self.timer = QTimer()
        self.timer.timeout.connect(self.tick)
        self.timer.start(10000)

    @staticmethod
    def key(version):
        match = re.fullmatch(r'(\d+)\.(\d+)\.(\d+)', version)
        if not match:
            raise ValueError('unexpected version ' + repr(version))
        return tuple(map(int, match.groups()))

    @staticmethod
    def read(url, limit=2 * 1024 * 1024):
        from urllib.request import Request, urlopen
        with urlopen(Request(url, headers={'User-Agent': 'UVSpeed-updater'}), timeout=15) as response:
            data = response.read(limit + 1)
        if len(data) > limit:
            raise ValueError('the download is too large')
        return data

    def fetch(self):
        # Not api.github.com: it allows 60 anonymous requests an hour per address, shared by a whole office.
        info = json.loads(self.read('https://github.com/%s/releases/latest/download/update.json' % self.repo))
        self.key(info['version'])
        if not re.fullmatch('[0-9a-f]{64}', info['sha256']):
            raise ValueError('the release has no SHA-256')
        return {'version': info['version'], 'sha256': info['sha256'], 'notes': info['notes'][:1500],
                'url': 'https://github.com/%s/releases/download/v%s/UVSpeed.py' % (self.repo, info['version'])}

    def download(self, release):
        data = self.read(release['url'])
        if hashlib.sha256(data).hexdigest() != release['sha256']:
            raise ValueError('SHA-256 does not match')
        if ("\nVERSION = '%s'" % release['version']).encode() not in data:
            raise ValueError('the file is not version ' + release['version'])
        compile(data, 'UVSpeed.py', 'exec')
        return data

    def run(self, work, done, failed):
        def body():
            try:
                call, value = done, work()
            except Exception as exc:
                call, value = failed, str(exc) or type(exc).__name__
            if not self.closed:
                utils.executeDeferred(lambda: self.closed or call(value))
        threading.Thread(target=body, name='UVSpeed updates', daemon=True).start()

    def tick(self):
        self.timer.start(self.period)
        if self.box is not None:
            return
        if self.release is not None:
            self.offer(self.release)
        else:
            self.run(self.fetch, self.offer,
                     lambda text: om.MGlobal.displayInfo('UVSpeed update check: ' + text))

    def offer(self, release):
        self.release = None
        if self.key(release['version']) <= self.seen:
            return
        if (QApplication.mouseButtons() != B.NoButton or QApplication.activeModalWidget() is not None or
                QApplication.activePopupWidget() is not None):
            self.release = release  # Never interrupt a drag or a dialog.
            self.timer.start(3000)
            return
        install = self.show('Доступна версия %s (установлена %s).\n\n%s' % (
            release['version'], VERSION, release['notes']), 'Скачать и установить', 'Позже')

        def answered(*_):
            accepted = self.box.clickedButton() is install
            self.dismiss()
            if accepted:
                self.run(lambda: self.download(release), lambda data: self.install(release, data), self.failed)
            else:
                self.seen = self.key(release['version'])
        self.box.finished.connect(answered)

    def replace(self, path, version, data):
        """Install data unless the file is as new already. Returns the version it had."""
        import msvcrt
        # Every Maya session updates the same file. Closing the lock file, or a crash, frees the lock.
        with open(path + '.lock', 'ab') as lock:
            try:
                msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
            except PermissionError:
                raise RuntimeError('UVSpeed сейчас обновляет другой сеанс Maya. '
                                   'Обновление будет предложено снова.') from None
            with open(path, 'rb') as stream:
                old = stream.read()
            found = re.search(rb"^VERSION = '(\d+\.\d+\.\d+)'", old, re.MULTILINE)
            if not found:
                raise ValueError('не удалось определить версию файла ' + path)
            installed = found[1].decode()
            if self.key(installed) >= self.key(version):
                return installed
            made = []
            try:
                for content, target in ((old, path + '.bak'), (data, path)):
                    handle, name = tempfile.mkstemp('.new', os.path.basename(path) + '.', os.path.dirname(path))
                    made.append((name, target))
                    with os.fdopen(handle, 'wb') as stream:
                        stream.write(content)
                for name, target in made:
                    os.replace(name, target)
            finally:
                for name, _ in made:
                    if os.path.exists(name):
                        os.remove(name)
            return installed

    def install(self, release, data):
        version = release['version']
        try:
            old = self.replace(cmds.pluginInfo('UVSpeed', q=True, path=True), version, data)
        except Exception as exc:
            self.failed(str(exc))
            return
        if self.key(old) < self.key(version):
            text = 'Версия %s установлена.' % version
        else:
            version, text = old, 'На диске уже есть версия %s.' % old
        self.seen = self.key(version)
        self.show(text + ' Она заработает после перезапуска Maya.', 'OK')
        self.box.finished.connect(self.dismiss)

    def failed(self, text):
        om.MGlobal.displayWarning('UVSpeed update: ' + text)
        self.show('Обновление не установлено:\n' + text, 'OK')
        self.box.finished.connect(self.dismiss)

    def show(self, text, *buttons):
        """Modeless: the scene stays usable. Returns the first button."""
        self.dismiss()
        main = next((w for w in QApplication.topLevelWidgets() if w.objectName() == 'MayaWindow'), None)
        self.box = QMessageBox(main)
        self.box.setWindowTitle('UVSpeed')
        self.box.setWindowModality(Qt.WindowModality.NonModal)
        self.box.setAttribute(Qt.WidgetAttribute.WA_ShowWithoutActivating)
        self.box.setTextFormat(Qt.TextFormat.PlainText)
        self.box.setText(text)
        added = [self.box.addButton(b, QMessageBox.ButtonRole.AcceptRole if i == 0 else
                                    QMessageBox.ButtonRole.RejectRole) for i, b in enumerate(buttons)]
        self.box.show()
        return added[0]

    def dismiss(self, *_):
        box, self.box = self.box, None
        if box is not None and shiboken6.isValid(box):
            box.hide()
            box.deleteLater()

    def close(self):
        self.closed = True
        self.timer.stop()
        self.dismiss()


class Views:
    def __init__(self):
        self.filters = {}
        self.popup = UVPopup()
        self.index_cache = UVIndexCache()
        self.stats = ShellStats(self.index_cache)
        self.moves = ToolkitMove()
        self.tree_key = TreeSelectionKey()
        self.updates = Updates()
        self.mover = ShellMove(self.index_cache)
        self.move_checked = False
        self.scan = QTimer()
        self.scan.timeout.connect(self.attach)
        # Maya can recreate the UV panel without a Qt focus change.
        self.scan.start(750)
        self.attach()

    def attach(self):
        if QApplication.closingDown() or QApplication.activeModalWidget() is not None:
            return
        for w in list(self.filters):
            if not shiboken6.isValid(w):
                self.filters.pop(w).close()
            elif self.filters[w].gpu:
                self.filters[w].gpu.check_camera()
                if self.filters[w].gpu_move:
                    self.filters[w].gpu_move.attach_menu()
                    self.filters[w].gpu_move.look.update()
                    self.filters[w].multi.schedule()
        visible = set(cmds.getPanel(visiblePanels=True) or ())
        uvs = visible.intersection(cmds.getPanel(sty='polyTexturePlacementPanel') or ())
        models = visible.intersection(cmds.getPanel(type='modelPanel') or ())
        if uvs:
            try:
                self.popup.install()
            except Exception as exc:
                self.popup.checked = True
                om.MGlobal.displayWarning('UVSpeed popup: ' + str(exc))
            self.stats.install()
            if not self.move_checked or self.moves.replaced_by_maya():
                self.move_checked = True
                try:
                    self.moves.install()
                except Exception as exc:
                    om.MGlobal.displayWarning('UVSpeed nudge: ' + str(exc))
            try:
                self.tree_key.install()
            except Exception as exc:
                om.MGlobal.displayWarning('UVSpeed UV Toolkit selection: ' + str(exc))
        elif self.stats.handle is not None:
            self.stats.clear()
        active = {w.parentWidget().objectName() for w in self.filters
                  if w.isVisible() and w.parentWidget() is not None}
        needed = (models | uvs) - active
        if not needed:
            return
        # Closing and reopening can leave two controls with the same Maya name.
        for window in QApplication.topLevelWidgets():
            if not window.isVisible():
                continue
            for panel in needed:
                # By name: ShellShifter may hold the panel's stack as a plain QWidget wrapper,
                # and findChildren(QStackedWidget) skips it then.
                for stack in window.findChildren(QWidget, panel):
                    for w in stack.children():
                        if (w.isWidgetType() and w.isVisible() and w not in self.filters and
                                w.metaObject().className() in ('QmayaGLWidget','QmayaDXWidget')):
                            self.filters[w] = ViewInput(w, panel in uvs, panel, self.mover)

    def close(self):
        self.release()
        self.popup.close()
        self.stats.close()
        self.moves.close()
        self.tree_key.close()

    def release(self):
        self.updates.close()
        self.mover.close()
        self.index_cache.clear()
        self.scan.stop()
        for w, f in self.filters.items():
            f.close()
            if shiboken6.isValid(w):
                w.removeEventFilter(f)
        self.filters.clear()


def _exiting(*_):
    """Maya 2027 crashes in shiboken6 at exit while wrappers of its windows are alive."""
    # Only the Qt part of close(): the rest ends with the process.
    if _instance is not None:
        _instance.release()
        QApplication.sendPostedEvents(None, QEvent.DeferredDelete)
        gc.collect()


def initializePlugin(obj):
    global _instance, _exit_callback
    plugin = om.MFnPlugin(obj, 'Maya Upgrade', VERSION, 'Any')
    if not cmds.about(batch=True):
        plugin.registerCommand(ShellCountCommand.command, ShellCountCommand)
        plugin.registerCommand(NudgeGate.name, NudgeGate)
        plugin.registerCommand(PopupMeshes.command, PopupMeshes)
        _instance = Views()
        _exit_callback = om.MSceneMessage.addCallback(om.MSceneMessage.kMayaExiting, _exiting)


def uninitializePlugin(obj):
    global _instance
    if _instance is not None:
        om.MMessage.removeCallback(_exit_callback)
        _instance.close()
        _instance = None
        om.MFnPlugin(obj).deregisterCommand(PopupMeshes.command)
        om.MFnPlugin(obj).deregisterCommand(NudgeGate.name)
        om.MFnPlugin(obj).deregisterCommand(ShellCountCommand.command)
