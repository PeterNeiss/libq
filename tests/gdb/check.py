# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""The gdb printers show what q::to_string prints.

    python3 check.py <gdb> <tools/gdb/libq_printers.py> <values program>

Runs the program (values.cpp) alone for its "name = text" lines, then under gdb for the same variables, and compares.
And a backtrace names a num's type by its text.
"""

import os
import subprocess
import sys

READ = """
import gdb
frame = gdb.selected_frame().older()
while frame.name() != "main":
    frame = frame.older()
for name in {names!r}:
    print("= " + name + " = " + str(frame.read_var(name).format_string()).replace("\\n", " "))
"""


def main(gdb, printers, program):
    env = {**os.environ, "ASAN_OPTIONS": "detect_leaks=0"}  # (the leak check cannot run under a debugger)
    said = subprocess.run([program], capture_output=True, text=True, check=True, env=env).stdout
    want = dict(line.split(" = ", 1) for line in said.splitlines())
    commands = [
        "set debuginfod enabled off",
        "set disable-randomization off",  # (a container may forbid it)
        "source " + printers,
        "break stop_here",
        "run",
        "python exec(" + repr(READ.format(names=list(want))) + ")",
        "backtrace",
        "kill",
    ]
    args = [gdb, "-nx", "-batch"] + [a for c in commands for a in ("-ex", c)] + [program]
    run = subprocess.run(args, capture_output=True, text=True, env=env)
    got = dict(line[2:].split(" = ", 1) for line in run.stdout.splitlines() if line.startswith("= "))
    failed = [name for name in want if got.get(name) != want[name]]
    for name in failed:
        print(f"{name}: gdb shows {got.get(name)!r}, to_string is {want[name]!r}")
    if 'stop_here(q::id<"[0..100] 1/4">)' not in run.stdout:
        failed.append("backtrace")
        print("backtrace: no stop_here(q::id<\"[0..100] 1/4\">)")
    if failed:
        print(run.stdout[-2000:], run.stderr[-2000:], sep="\n")
    print(f"{len(want)} values, {len(failed)} failures")
    return 1 if failed or not want else 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
