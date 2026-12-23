"""UVSpeed (formerly ViewFlow): Maya 2027 UV Shell marquee, GPU UV navigation, input coalescing, UV Toolkit shell counts and selection key, index-preserving nudge, smooth preview cap.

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

"""
import gc
import hashlib
import json
import math
import os
import re
import shutil
import struct
import sys
import threading
from time import perf_counter

from maya import cmds, utils
from maya.api import OpenMaya as om
from PySide6.QtGui import QCursor, QImage, QMouseEvent, QPainter, QPen, QRegion
from PySide6.QtCore import QRectF, QPoint, QPointF, QEvent, QObject, Qt, QTimer
from PySide6.QtWidgets import QWidget, QApplication, QMessageBox
import shiboken6

VERSION = '2.3.1'  # The release workflow and the updater look for this exact line.


def maya_useNewAPI():
    pass


_instance = None
_exit_callback = None
E = QEvent.Type
B = Qt.MouseButton
K = Qt.KeyboardModifier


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


class ShellStats:
    """Memoize UV Toolkit's count for one mesh, with exact component equality."""
    proc = 'uvTkUpdateSelectionCompInfo'
    digest = '2f9b7d3a816387e45d645d5f29747725b1ecd7e973515bc1d29b86ee3784ccae'
    limit = 4000000

    def __init__(self):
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
            self.entries.clear()

    def clear(self):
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
        if (obj.apiType() != om.MFn.kMeshMapComponent or not path.node().hasFn(om.MFn.kMesh)
                or path.isInstanced()):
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
        signature = (mesh.currentUVSetName(), mesh.numUVs(), mesh.numPolygons, size)
        for i, (key, saved, total) in enumerate(self.entries):
            if signature == key and comp.isEqual(saved):
                self.entries.insert(0, self.entries.pop(i))
                self.hits += 1
                return total
        self.misses += 1
        total = len(cmds.polyEvaluate(activeUVShells=True) or [])
        # Maya may reuse the live component. Keep a private copy for equality checks.
        snapshot = om.MFnSingleIndexedComponent()
        saved = snapshot.create(om.MFn.kMeshMapComponent)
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


class SmoothCap:
    """Smooth Mesh Preview makes VP2's first draw of heavy scenes take minutes
    (John Deere T5: 170 s at level 2, 51 s at level 1, 22 s with preview off).
    After open/import: lower levels above LEVEL to LEVEL, hide the preview, then bring it back
    in idle steps of about BUDGET faces so Maya stays usable meanwhile."""
    LEVEL = 2
    BUDGET = 40000
    # One 1.1M-face mesh alone froze Maya for 11 s; such meshes keep the preview off.
    SKIP = 500000

    def __init__(self):
        self.queue = []  # (MObjectHandle, displaySmoothMesh value), smallest meshes first
        self.faces = {}  # MObjectHandle.hashCode() -> face count
        S = om.MSceneMessage
        self.ids = [S.addCallback(S.kAfterOpen, self.defer),
                    S.addCallback(S.kAfterImport, self.defer),
                    S.addCallback(S.kBeforeSave, self.finish),
                    S.addCallback(S.kBeforeNew, self.drop),
                    S.addCallback(S.kBeforeOpen, self.drop)]

    def defer(self, *_):
        found = []
        skipped = 0
        it = om.MItDependencyNodes(om.MFn.kMesh)
        while not it.isDone():
            obj = it.thisNode()
            fn = om.MFnDependencyNode(obj)
            shown = fn.findPlug('displaySmoothMesh', False)
            # A locked or connected plug raises on write, which would strand meshes already hidden.
            if shown.asInt() and shown.isFreeToChange() == om.MPlug.kFreeToChange:
                # Plug writes skip the undo queue, so Undo cannot bring back the slow state.
                level = fn.findPlug('smoothLevel', False)
                if level.asInt() > self.LEVEL and level.isFreeToChange() == om.MPlug.kFreeToChange:
                    level.setInt(self.LEVEL)
                try:
                    faces = om.MFnMesh(obj).numPolygons
                except RuntimeError:
                    faces = 0
                if faces > self.SKIP:
                    skipped += 1
                else:
                    found.append((faces, om.MObjectHandle(obj), shown.asInt()))
                shown.setInt(0)
            it.next()
        found.sort(key=lambda f: f[0])
        self.queue += [f[1:] for f in found]
        self.faces.update((f[1].hashCode(), f[0]) for f in found)
        if found:
            om.MGlobal.displayInfo('UVSpeed: smooth preview level %d returns to %d meshes in the background' % (self.LEVEL, len(found)))
            cmds.evalDeferred(self.step, lowestPriority=True)
        if skipped:
            om.MGlobal.displayWarning('UVSpeed: smooth preview left off on %d meshes over %d faces' % (skipped, self.SKIP))

    def restore(self, limit=None):
        done = 0
        while self.queue and (limit is None or not done or done + self.faces.get(self.queue[0][0].hashCode(), 0) <= limit):
            handle, value = self.queue.pop(0)
            if handle.isValid():
                om.MFnDependencyNode(handle.object()).findPlug('displaySmoothMesh', False).setInt(value)
                done += self.faces.get(handle.hashCode(), 0)

    def step(self):
        if not self.queue:
            return
        self.restore(self.BUDGET)
        cmds.refresh()
        if self.queue:
            cmds.evalDeferred(self.step, lowestPriority=True)
        else:
            om.MGlobal.displayInfo('UVSpeed: smooth preview restored')

    def finish(self, *_):
        # Saving mid-restore must not write meshes with the preview still off.
        self.restore()

    def drop(self, *_):
        self.queue = []
        self.faces = {}

    def close(self):
        om.MMessage.removeCallbacks(self.ids)
        self.ids = []
        self.restore()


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
    library = None
    checked = False

    @classmethod
    def find(cls, widget):
        if not cls.checked:
            cls.checked = True
            import hashlib, os
            from pathlib import Path
            if os.name != 'nt':
                return None
            for name, digest in (
                    ('3dGraphics.dll', '6f03fd01cbd68fba7c3b1fd7aaaf83e2870d8ed7d16ee74d39b4105955ec78de'),
                    ('ImageUI.dll', 'a5cce6b21af9252ab04e3b3839e0f8d43693c85eb9832a6d2d898c072ccbde4d')):
                path = Path(os.environ['MAYA_LOCATION']) / 'bin' / name
                if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
                    return None
                loaded = _ct.WinDLL(str(path))
            cls.read = getattr(loaded, '?getView@?$TiiView_generic@TTrgbaPoint32@@@@QEAAXAEAVTdblRect@@@Z')
            cls.write = getattr(loaded, '?view@?$TiiView_generic@TTrgbaPoint32@@@@QEAAXAEBVTdblRect@@@Z')
            for fn in (cls.read, cls.write):
                fn.argtypes = [_ct.c_void_p, _ct.POINTER(_ct.c_double)]
                fn.restype = None
            cls.library = loaded
        if not cls.library or widget.metaObject().className() != 'QmayaGLWidget':
            return None
        # QmayaGLWidget::mouseMoveEvent and TiiView_generic<TrgbaPoint32> constructor.
        ptr = _ct.c_void_p.from_address
        obj = ptr(shiboken6.getCppPointer(widget)[0] + 0x30).value
        if obj and ptr(obj).value == cls.library._handle + 0x16fa28:
            return obj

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


def isolated(panel):
    """The UV editor shows only the faces of displayFacesWithGroupId."""
    try:
        return bool(cmds.textureWindow(panel, exists=True)
                    and cmds.textureWindow(panel, q=True, useFaceGroup=True))
    except RuntimeError:
        return False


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
        self.clear_nodes()
        lines, points = [], []
        vertices = 0
        self.isolated = isolated(self.panel)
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
        face_x, face_y = u[ids], v[ids]
        self.bounds = (float(face_x.min()), float(face_x.max()),
                       float(face_y.min()), float(face_y.max()))
        self._shell_bounds = None
        self._legacy = None
        self._edges = None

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


class ShellMarquee:
    def __init__(self, owner):
        self.owner = owner
        self.view = owner.view
        self.press = self.move = self.box = None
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

    def enclosed(self):
        clock = perf_counter()
        hilite = om.MGlobal.getHiliteList()
        # Constraints, modifiers and nonstandard display modes stay native.
        if (hilite.length() < 100
                # Maya keeps the isolate set in the scene even when the filter is off.
                or isolated(self.owner.panel)
                or (cmds.optionVar(exists='textureWindowShaderFacesMode')
                    and cmds.optionVar(q='textureWindowShaderFacesMode') != 0)
                or cmds.selectType(q=True, polymeshFace=True)
                or cmds.selectType(q=True, polymeshUV=True)):
            return self._refuse('unsupported_selection_context')
        mode = cmds.polySelectConstraint(q=True, mode=True)
        if (mode not in (0, [0], (0,))
                or cmds.symmetricModelling(q=True,symmetry=True)):
            return self._refuse('constraint_or_symmetry_active')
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
        option = 'viewFlowDisableMarqueeShellBounds'
        shell_bounds = not (cmds.optionVar(exists=option)
                            and cmds.optionVar(q=option))
        current = {}
        budget = 8000000
        found = om.MSelectionList()
        t_read = t_pick = t_pack = 0.0
        built = 0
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
                entry = ShellIndex(mesh, arrays, np, raws)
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
                      'built': built, 'faces': picked,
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
        self._tso_at_press = None
        self._ordered_at_press = False
        self._mutation_started = False

    def replay(self, reason='replayed'):
        events = self.press, self.move
        self.clear()
        self.owner.sending = True
        # ShellShifter's segment picker already saw this gesture. A second press would stay open in it.
        picker = getattr(sys.modules.get('uv_straight_pick'), '_session', None)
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
                self.press = event.clone()
                return True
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
            if (self.move and self.press.modifiers() == event.modifiers() == K.NoModifier and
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
            self.replay('not_plain_drag')
        elif kind in (E.MouseMove,E.MouseButtonPress,E.KeyPress,E.KeyRelease,E.Wheel,E.MouseButtonDblClick):
            if kind==E.KeyPress and event.key()==Qt.Key_Escape:
                self.clear()
            else:
                self.replay('gesture_changed')
        return False



class ViewInput(QObject):
    def __init__(self, view, uv, panel=''):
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

    def install(self, release, data):
        try:
            path = cmds.pluginInfo('UVSpeed', q=True, path=True)
            with open(path + '.new', 'wb') as stream:
                stream.write(data)
            shutil.copy2(path, path + '.bak')
            os.replace(path + '.new', path)
        except Exception as exc:
            self.failed(str(exc))
            return
        self.seen = self.key(release['version'])
        self.show('Версия %s установлена. Она заработает после перезапуска Maya.' % release['version'], 'OK')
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
        self.stats = ShellStats()
        self.moves = ToolkitMove()
        self.tree_key = TreeSelectionKey()
        self.smooth = SmoothCap()
        self.updates = Updates()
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
                            self.filters[w] = ViewInput(w, panel in uvs, panel)

    def close(self):
        self.release()
        self.popup.close()
        self.stats.close()
        self.moves.close()
        self.tree_key.close()
        self.smooth.close()

    def release(self):
        self.updates.close()
        self.scan.stop()
        for w, f in self.filters.items():
            f.close()
            if shiboken6.isValid(w):
                w.removeEventFilter(f)
        self.filters.clear()


def _exiting(*_):
    """Maya 2027 crashes in shiboken6 at exit while wrappers of its windows are alive."""
    # Only the Qt part of close(): restoring smooth previews could redraw heavy meshes.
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
