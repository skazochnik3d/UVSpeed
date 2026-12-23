"""Run: mayapy test_updates.py. No network, no Maya window."""
import hashlib
import json
import os
import tempfile
from unittest.mock import Mock

os.environ['QT_QPA_PLATFORM'] = 'offscreen'
from PySide6.QtWidgets import QApplication
app = QApplication.instance() or QApplication([])
import UVSpeed as uv


def answers(body, digest=None, tag='v99.0.0'):
    digest = digest or 'sha256:' + hashlib.sha256(body).hexdigest()
    info = {'tag_name': tag, 'body': '<b>notes</b>', 'assets': [{'name': 'UVSpeed.py', 'digest': digest}]}
    return lambda url, limit=0: json.dumps(info).encode() if 'api.github.com' in url else body


def refused(call):
    try:
        call()
    except Exception:
        return True
    return False


class Now(uv.Updates):
    def run(self, work, done, failed):
        try:
            value = work()
        except Exception as exc:
            failed(str(exc))
        else:
            done(value)


uv.om = Mock()
good = b"\nVERSION = '99.0.0'\n"
folder = tempfile.mkdtemp()
path = os.path.join(folder, 'UVSpeed.py')
uv.cmds.pluginInfo = lambda *a, **k: path


def fresh(read):
    with open(path, 'wb') as stream:
        stream.write(b'old')
    updates = Now()
    updates.read = read
    updates.tick()
    return updates


def on_disk():
    with open(path, 'rb') as stream:
        return stream.read()


assert uv.Updates.key('v2.10.0') > uv.Updates.key('2.9.9')
assert refused(lambda: uv.Updates.key('2.3'))

u = fresh(answers(good, tag='v' + uv.VERSION))
assert u.box is None, 'the current version must not be offered'

u = fresh(answers(good))
u.box.buttons()[1].click()
assert on_disk() == b'old' and u.box is None
u.tick()
assert u.box is None, 'Later must hold until the next Maya start'

u = fresh(answers(good))
u.box.buttons()[0].click()
assert on_disk() == good and open(path + '.bak', 'rb').read() == b'old'
assert not os.path.exists(path + '.new') and 'перезапуска' in u.box.text()
u.tick()
u.close()
assert u.box is None

for bad in (answers(good, 'sha256:' + '0' * 64), answers(b"\nVERSION = '98.0.0'\n"),
            answers(good + b'def broken(')):
    u = fresh(bad)
    u.box.buttons()[0].click()
    assert on_disk() == b'old' and 'не установлено' in u.box.text()
    u.close()

assert fresh(answers(good, 'none')).box is None, 'a release without SHA-256 must not be offered'
print('OK')
