"""Check selected modules can be imported together without a whole-project build."""

import os
import re
import subprocess
import sys
import tempfile

modules = sys.argv[1:]
if not modules or not all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", m) for m in modules):
    raise SystemExit("Specify individual module names")
with tempfile.TemporaryDirectory() as tmp:
    for module in modules:
        subprocess.run(
            [
                "lean",
                "-DautoImplicit=false",
                "-o",
                f"{tmp}/{module}.olean",
                f"lean/{module}.lean",
            ],
            check=True,
            timeout=240,
        )
    code = "".join(f"import {module}\n" for module in modules)
    env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
    subprocess.run(
        ["lean", "--stdin"], text=True, input=code, env=env, check=True, timeout=240
    )
    print("Shared import:", ", ".join(modules))
