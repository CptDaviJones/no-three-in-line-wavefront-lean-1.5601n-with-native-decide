"""Reproduce the 40 x 40 Lean proof, using only Python's standard library.

From the project root, after building UniversalSweep and MovingDeadline:
    lake env python tools/prellberg_verify.py --jobs 8

Default mode recompiles the checker from Lean sources and computes every group.
Only use --resume with your own trusted build directory. No result file or C++
program supplies bounds to Lean. See docs/prellberg-15601.md.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import platform
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
BASE = Path("Conjectures/NoThreeInLine/Prellberg")
OUT = Path(".lake/build/lib/lean") / BASE
LOG = Path(".lake/build/prellberg")
CORE = "Tables Compute Run Plan".split()
MATH = (
    "Data LineTable Mass Lines Bernstein Blend Walls Rays Bands Lattice Buffer Scan "
    "Geometry Clock Donors Scene Grid Variation Leading Angular Pairs Spatial Scale "
    "Extremal BlockCases"
).split()
SUFFIX = {"Windows": "dll", "Darwin": "dylib"}.get(platform.system(), "so")
LIB = LOG / ("PrellbergCheck." + SUFFIX)
OPTIONS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxHeartbeats=4000000",
           "-DmaxSynthPendingDepth=3", "--tstack=131072"]
BLOCKS = [f"B{j:02d}{g}" for j in range(40) for g in range(j//10 + 1)]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, label, append=False):
    """Stop immediately on any failed Lean or compiler call."""
    text = [str(x) for x in args]
    print("+", *text, flush=True)
    t = time.monotonic()
    with (LOG / (label + ".log")).open("ab" if append else "wb") as stream:
        rc = subprocess.run(text, stdout=stream, stderr=subprocess.STDOUT).returncode
    duration = time.monotonic() - t
    if rc:
        print((LOG / (label + ".log")).read_text(encoding="utf-8", errors="replace"), flush=True)
        raise SystemExit(f"{label} exited with code {rc}")
    print(f"PASS {label} {duration:.3f}s", flush=True)
    return duration


def lean(name, jobs=3, extra=()):
    src = BASE / (name + ".lean")
    obj = OUT / (name + ".olean")
    return run(["lean", f"-j{jobs}", *OPTIONS, *extra, "-o", obj, src], Path(name).name)


def core_key():
    files = [*(BASE / (name + ".lean") for name in CORE),
             *(OUT / (name + ".olean") for name in CORE), LIB, Path(__file__)]
    identity = {p.name: sha(p) for p in files}
    identity["version"] = subprocess.check_output(["lean", "--version"], text=True).strip()
    return identity


def core(resume=False):
    """Only depend on the pinned Lean toolchain. Build the fast evaluator afresh."""
    receipt = LOG / "core.json"
    if resume and receipt.exists():
        try:
            if core_key() == json.loads(receipt.read_text(encoding="utf-8")):
                print("Reusing local checker", flush=True)
                return
        except (FileNotFoundError, ValueError):
            pass
    objects = []
    for name in CORE:
        c = LOG / (name + ".c")
        o = LOG / (name + ".o")
        lean(name, extra=("-c", c))
        pic = [] if os.name == "nt" else ["-fPIC"]
        run(["leanc", "-O3", *pic, "-c", c, "-o", o], name + "-object")
        objects.append(o)
    run(["leanc", "-O3", "-shared", *objects, "-o", LIB], "link")
    receipt.write_text(json.dumps(core_key(), sort_keys=True, indent=2), encoding="utf-8")


def math():
    for name in MATH:
        lean(name)
    run(["lean", "-j2", *OPTIONS, "tools/PrellbergTheory.lean"], "theory")
    print((LOG / "theory.log").read_text(encoding="utf-8"), flush=True)


def checks(names, jobs, resume):
    """Each native_decide elaborates in its own Lean process."""
    if not LIB.exists():
        raise SystemExit("Run --stage core before a partial numerical replay")
    identity = core_key()
    receipt_core = LOG / "core.json"
    if not receipt_core.is_file() or identity != json.loads(receipt_core.read_text(encoding="utf-8")):
        raise SystemExit("Checker has changed. Rebuild with --stage core.")
    for name in names:
        stem = "Coverage/" + name
        obj = OUT / (stem + ".olean")
        key = dict(identity, source=sha(BASE / (stem + ".lean")))
        receipt = LOG / (name + ".json")
        if resume and obj.exists() and receipt.exists():
            old = json.loads(receipt.read_text(encoding="utf-8"))
            if key == old["inputs"] and sha(obj) == old["output"]:
                print("Reusing local result", name, flush=True)
                continue
        extra = () if name in {"B000", "B010", "B020", "B030"} else (
            "--load-dynlib=" + str(LIB.resolve()),)
        elapsed = lean(stem, jobs, extra)
        record = {"inputs": key, "output": sha(obj), "seconds": elapsed}
        receipt.write_text(json.dumps(record, sort_keys=True, indent=2), encoding="utf-8")


def finish(require_receipts=False):
    if require_receipts:
        identity = core_key()
        for name in BLOCKS:
            record = json.loads((LOG / (name + ".json")).read_text(encoding="utf-8"))
            src = BASE / "Coverage" / (name + ".lean")
            obj = OUT / "Coverage" / (name + ".olean")
            if record["inputs"] != dict(identity, source=sha(src)) or record["output"] != sha(obj):
                raise SystemExit("Inconsistent build receipt for " + name)
    names = CORE + MATH + ["Coverage/" + name for name in BLOCKS]
    for name in names:
        src, obj = BASE / (name + ".lean"), OUT / (name + ".olean")
        if not obj.exists() or obj.stat().st_mtime_ns < src.stat().st_mtime_ns:
            raise SystemExit(f"Missing or outdated {obj}. Rebuild the relevant stage.")
    lean("Certificate")
    lean("Result")
    run(["lean", "-j2", *OPTIONS, "tools/PrellbergAxioms.lean"], "axioms")
    print((LOG / "axioms.log").read_text(encoding="utf-8"), flush=True)
    run(["lean", "-j2", "--tstack=131072", "--run", "tools/PrellbergReplay.lean"], "replay")
    print("\n".join((LOG / "replay.log").read_text(encoding="utf-8").splitlines()[-6:]), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=["all", "core", "math", "checks", "finish"], default="all")
    parser.add_argument("--jobs", type=int, default=max(1, min(8, os.cpu_count() or 1)))
    parser.add_argument("--resume", action="store_true", help="reuse trusted local calculation receipts")
    parser.add_argument("--block", choices=BLOCKS, action="append", help="one or more blocks in --stage checks")
    args = parser.parse_args()
    if args.jobs < 1 or (args.block and args.stage != "checks"):
        parser.error("Use positive --jobs and choose --stage checks for --block")
    if not os.environ.get("LEAN_PATH"):
        parser.error("run this script via lake env")
    os.chdir(ROOT)
    if not all(shutil.which(x) for x in ("lean", "leanc")):
        raise SystemExit("lean and leanc must be on PATH")
    (OUT / "Coverage").mkdir(parents=True, exist_ok=True)
    LOG.mkdir(parents=True, exist_ok=True)
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    if args.stage in ("all", "core"):
        core(args.resume)
    if args.stage in ("all", "math"):
        math()
    if args.stage in ("all", "checks"):
        checks(args.block or BLOCKS, args.jobs, args.resume)
    if args.stage in ("all", "finish"):
        finish(require_receipts=args.stage == "all")


if __name__ == "__main__":
    main()
