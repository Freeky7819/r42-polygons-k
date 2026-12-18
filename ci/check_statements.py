"""Check the frozen definitions and theorem headers, normalizing CRLF to LF."""

from hashlib import sha256
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"


def check(name, block, expected):
    digest = sha256(block.encode("utf-8")).hexdigest()
    if digest != expected:
        raise SystemExit(f"{name}: expected {expected}, got {digest}")
    print(f"{name}: SHA-256 {digest} OK")


def header(source, name):
    marker = f"theorem {name} "
    if source.count(marker) != 1:
        raise SystemExit(f"Expected one declaration of {name}")
    start = source.index(marker)
    return source[start : source.index(":= by", start) + len(":= by")]


# The original freeze (5455860) covers the definitions and the two main results.
defs = (LEAN / "R42Defs.lean").read_text(encoding="utf-8")
statements = (LEAN / "R42Statements.lean").read_text(encoding="utf-8")
check(
    "R42Defs",
    defs[defs.index("noncomputable section") : defs.index("end R42")].strip(),
    "fa4ef71c394eabcdd98e7d38f0c2454ee42d9953722112f916a566a46f3d5245",
)
check(
    "euclidean_bound",
    header(statements, "euclidean_bound"),
    "d1475256520a91112055f521eafebe9ad1e586bd3f7ad956a2bb103eac030816",
)
check(
    "reversible_local",
    header(statements, "reversible_local"),
    "af90836934b067672c11ace0a0e1f07f1b40755486990dc90700ae82a74f75b6",
)

# Freeze the negative control separately at the public release (81e69ba).
triangle = (LEAN / "Triangle.lean").read_text(encoding="utf-8")
check(
    "Triangle.negative_control",
    header(triangle, "negative_control"),
    "cc4443762ca25c8bdfa7056bf8d8f1a6d4e3891028d4a4335be186314535965b",
)
