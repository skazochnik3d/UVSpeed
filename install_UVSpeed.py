"""Drag and drop this file into a Maya viewport to install UVSpeed."""
import os
import shutil

NAME = 'UVSpeed'
OLD = 'ViewFlow'  # Former name; it registers the same commands, so only one may be loaded.


def install():
    from maya import cmds
    source = os.path.join(os.path.dirname(os.path.abspath(__file__)), NAME + '.py')
    if not os.path.isfile(source):
        raise RuntimeError('%s.py must be next to the installer: %s' % (NAME, source))
    target_dir = os.path.normpath(os.path.join(cmds.internalVar(userAppDir=True), cmds.about(version=True), 'plug-ins'))
    target = os.path.join(target_dir, NAME + '.py')
    if not os.path.isdir(target_dir):
        os.makedirs(target_dir)

    for name in (OLD, NAME):
        if cmds.pluginInfo(name, q=True, loaded=True):
            cmds.unloadPlugin(name)
        if cmds.pluginInfo(name, q=True, registered=True):
            cmds.pluginInfo(name, e=True, autoload=False)
    shutil.copyfile(source, target)

    # The user plug-ins folder may not exist when Maya starts, so it can be missing from the path.
    paths = os.environ.get('MAYA_PLUG_IN_PATH', '').split(os.pathsep)
    if os.path.normcase(os.path.normpath(target_dir)) not in [os.path.normcase(os.path.normpath(p)) for p in paths if p]:
        os.environ['MAYA_PLUG_IN_PATH'] = os.pathsep.join([target_dir] + [p for p in paths if p])
    cmds.loadPlugin(target)
    cmds.pluginInfo(target, e=True, autoload=True)
    return target


def onMayaDroppedPythonFile(*_):
    from maya import cmds
    try:
        target = install()
    except Exception as exc:
        cmds.warning('%s install failed: %s' % (NAME, exc))
        if not cmds.about(batch=True):
            cmds.confirmDialog(title=NAME, message='Установка не удалась:\n%s' % exc, button=['OK'])
        raise
    text = '%s установлен и загружен.\n%s\nАвтозагрузка включена.' % (NAME, target)
    print(text)
    if not cmds.about(batch=True):
        cmds.confirmDialog(title=NAME, message=text, button=['OK'])
