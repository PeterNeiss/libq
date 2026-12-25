#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""The figures of docs/advanced/native-speed.md: cycles and instructions per element, native, careful and with libq.

    native.py [<include dir>] [<regex>]        (needs g++-16, perf and taskset; $CPU the core, $FLAGS more flags)

Builds native.cpp against the include directory (default: this working tree's) and runs each kernel at two repeat
counts; the difference is free of the start-up. The best of five runs. It fails when _careful and _libq differ.
"""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
COUNT = 1024
FORMS = ("native", "careful", "libq", "sum")


def main():
    include = sys.argv[1] if len(sys.argv) > 1 else str(HERE.parent.parent / "include")
    wanted = re.compile(sys.argv[2] if len(sys.argv) > 2 else "")
    source = HERE / "native.cpp"
    kernels = [k for k in re.findall(r"^KERNEL .*?(\w+_(?:%s))\(" % "|".join(FORMS), source.read_text(), re.M)
               if wanted.search(k)]
    hybrid = Path("/sys/devices/cpu_core").exists()  # (performance and efficiency cores count apart)
    events = ",".join(f"cpu_core/{e}/u" if hybrid else f"{e}:u" for e in ("cycles", "instructions"))
    with tempfile.TemporaryDirectory() as scratch:
        program = scratch + "/native"
        subprocess.run([os.environ.get("CXX", "g++-16"), "-std=c++26", "-freflection", "-O3", "-DNDEBUG", "-mfma",
                        *os.environ.get("FLAGS", "").split(), "-I" + include, str(source), "-o", program], check=True)

        def run(kernel, repeat):
            r = subprocess.run(["taskset", "-c", os.environ.get("CPU", "2"), "perf", "stat", "-x", "|", "-e", events,
                                program, kernel, str(repeat)], capture_output=True, text=True, check=True)
            counts = [line.split("|") for line in r.stderr.splitlines() if "|" in line]
            values = [float(c[0].replace(",", ".")) for c in counts if c[0][:1].isdigit() and "cpu_atom" not in c[2]]
            return values, r.stdout.strip()

        hashes = {}
        print(f"{'kernel':18s} {'cycles':>8s} {'instr.':>8s}")
        for kernel in kernels:
            low, high = (20, 120) if re.match("sin|exp|atan|fraction|full|phase", kernel) else (200, 1700)
            first = [run(kernel, low)[0] for _ in range(5)]
            second = [run(kernel, high)[0] for _ in range(5)]
            per = [(min(v[i] for v in second) - min(v[i] for v in first)) / ((high - low) * COUNT) for i in (0, 1)]
            print(f"{kernel:18s} {per[0]:8.2f} {per[1]:8.2f}", flush=True)
            name, _, form = kernel.rpartition("_")
            hashes.setdefault(name, {})[form] = run(kernel, 1)[1]
    differ = [n for n, h in hashes.items() if len({h[f] for f in ("careful", "libq", "sum") if f in h}) > 1]
    if differ:
        print("different results:", ", ".join(differ))
    return 1 if differ else 0


if __name__ == "__main__":
    sys.exit(main())
