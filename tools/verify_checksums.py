"""Verify every file listed in SHA256SUMS.txt, without normalizing line endings."""
from hashlib import sha256
from pathlib import Path
import re
import sys


def main():
    root = Path(__file__).resolve().parents[1]
    manifest = (root / "SHA256SUMS.txt").read_text(encoding="utf-8")
    seen = set()
    errors = 0
    for i, line in enumerate(manifest.splitlines(), 1):
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not match:
            sys.exit(f"Invalid checksum entry on line {i}")
        expected, name = match.groups()
        path = (root / name).resolve()
        if not path.is_relative_to(root) or path in seen:
            sys.exit(f"Invalid or duplicate file on line {i}")
        seen.add(path)
        try:
            actual = sha256(path.read_bytes()).hexdigest()
        except OSError as exc:
            print(f"Cannot read {name}: {exc}", file=sys.stderr)
            errors += 1
            continue
        if actual != expected:
            print(f"Mismatch in {name}\n  expected {expected}\n  found    {actual}", file=sys.stderr)
            errors += 1
    if not seen:
        sys.exit("Empty checksum manifest")
    if errors:
        sys.exit(f"SHA-256 verification failed for {errors} of {len(seen)} files.")
    print(f"SHA-256 verified for all {len(seen)} listed files.")


if __name__ == "__main__":
    main()
