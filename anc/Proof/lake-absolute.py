"""Run as lake env python3 /absolute/path/lake-absolute.py bash ... on Linux/WSL."""
import os
import sys

if len(sys.argv) < 2:
    raise SystemExit("expected a command and its arguments")
if not os.environ.get("LEAN_PATH"):
    raise SystemExit("no LEAN_PATH supplied by Lake")
for name in ("LEAN_PATH", "LEAN_SRC_PATH"):
    if os.environ.get(name):
        os.environ[name] = os.pathsep.join(
            os.path.realpath(x or os.curdir) for x in os.environ[name].split(os.pathsep)
        )
os.execvp(sys.argv[1], sys.argv[1:])
