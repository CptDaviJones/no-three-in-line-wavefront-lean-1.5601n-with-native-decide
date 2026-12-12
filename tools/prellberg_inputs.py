"""Audit provenance of the Lean tables, independently of the proof.

No third-party packages are needed. The optional argument is the directory
containing the original baseline/h.in and baseline/t.in.
"""
from pathlib import Path
import argparse
from hashlib import sha256
import re

SOURCE = "4484667001fc1735b639f91b60df1b3fec708551"
BASE = Path(__file__).resolve().parents[1] / "Conjectures/NoThreeInLine/Prellberg"
EXPECTED = {
    "h": (40, 0, "ab4cb6874e6927d74b2eacaf9d4de473fbfc25386b242f26f710cb60f94b0ec5"),
    "t": (41, 2**25, "004c26edbf39ab8d4bfcc063c04a6f90ffcafb555085b24e48285ca9e8ec2df2"),
}


def unpack(key, upstream=None):
    n, shift, expected = EXPECTED[key]
    lean = (BASE / "Tables.lean").read_text(encoding="utf-8")
    fields = lean.split("def " + key + "Row : Nat → Nat", 1)[1].split("  | _ =>", 1)[0]
    rows = re.findall(r"^  \| (\d+) => (0x[0-9a-f]+)$", fields, re.MULTILINE)
    if [int(i) for i, _ in rows] != list(range(n)):
        raise ValueError(f"{key}: incorrect row numbers")
    result = []
    for _, h in rows:
        number = int(h, 16)
        if number >> (26 * n):
            raise ValueError("extraneous high bits")
        result.append([((number >> (26*j)) % 2**26) - shift for j in range(n)])
    data = "".join(" ".join(map(str, row)) + "\n" for row in result).encode("ascii")
    actual = sha256(data).hexdigest()
    if actual != expected:
        raise ValueError(f"{key}: digest {actual} differs from upstream {expected}")
    if upstream is not None:
        original = (upstream / "baseline" / (key + ".in")).read_bytes()
        if original.replace(b"\r\n", b"\n") != data:
            raise ValueError(f"{key}: data differ from the original checkout")
    if result != list(map(list, zip(*result))):
        raise ValueError("non-symmetric input")
    print(f"{key}.in: {n} x {n}, SHA-256 {actual}")
    return result


def groups(h):
    return {f"B{j:02d}{g}": [i for i in range(10*g, min(j+1, 10*g+10)) if h[i][j] > 0]
            for j in range(40) for g in range(j//10 + 1)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, nargs="?")
    args = parser.parse_args()
    print("ThomasPrellberg/no-three-in-line-wavefront-certificate", SOURCE)
    h = unpack("h", args.upstream)
    unpack("t", args.upstream)
    pairs = groups(h)
    total = sum(sum(row) for row in h)
    top = max(max(row) for row in h)
    print("sum =", total, "maximum =", top)
    print("positive cells =", sum(v > 0 for row in h for v in row))
    print("representatives =", sum(map(len, pairs.values())))
    print("groups =", len(pairs), "nonempty =", sum(map(bool, pairs.values())))
    for name, cells in pairs.items():
        j, g = int(name[1:3]), int(name[3])
        method = "native_decide" if cells else "decide +kernel"
        code = (BASE / "Coverage" / (name + ".lean")).read_text(encoding="utf-8")
        line = f"theorem checked{j:02d}{g} : block {j} {g} = true := by {method}"
        if line not in code.splitlines():
            raise ValueError(f"Unexpected declaration in {name}")
    print("All table and group checks passed.")


if __name__ == "__main__":
    main()
