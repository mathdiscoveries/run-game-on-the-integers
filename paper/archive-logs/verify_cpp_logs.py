#!/usr/bin/env python3
"""Verify archived independent C++ solver logs (esg_v3.cpp and esr.cpp) for Proposition 5.

Note: both esg_v3.cpp and esr.cpp use 64-bit fingerprint-hashed memoization tables
without full-state collision comparison; this script checks the exact raw LF-split
result lines of all six archived log files by byte-for-byte line equality.
"""
import pathlib

d = pathlib.Path(__file__).resolve().parent


def raw_lines(name: str) -> list[bytes]:
    return (d / name).read_bytes().split(b"\n")


ts_lines = raw_lines("table_small.log")
assert ts_lines.count(b"misere d=5 deck=Z a=5..6: NN") == 1
assert ts_lines.count(b"misere d=5 deck=N a=5..6: NN") == 1
print("table_small.log: misere (6,5) N=N, Z=N verified")

a10n_lines = raw_lines("chain_a10d4mN.log")
assert a10n_lines.count(
    b"run 1 2026-11-20T07:33:33Z: A=10 D=4 play=misere deck=N capmul=1 capadd=0 rootcap=219 : N  states=870886 lookups=881857 real 38.82 user 2.38 sys 0.08 exit=0 "
) == 1
print("chain_a10d4mN.log (esg_v3): misere (10,4) N=N (870,886 states) verified")

f11_lines = raw_lines("falsify_chain_a11d4mZ.log")
assert f11_lines.count(
    b"run 1 2026-11-20T07:30:41Z: A=11 D=4 play=misere deck=Z capmul=1 capadd=0 rootcap=285 : N  states=11007243 lookups=11112272 real 423.19 user 51.87 sys 1.41 exit=0 "
) == 1
r11_lines = raw_lines("review_chain_a11d4mZ.log")
assert r11_lines.count(
    b"misere (11,4) deck Z cap=lemma rootcap=285 order=3 : N  nodes=2192116 stored=2191712 overwritten=404 hits=35709 cpu=15.6s"
) == 1
print("falsify+review chain_a11d4mZ.log (esg_v3 + esr): misere (11,4) Z=N (2 independent C++ solvers) verified")

sm_lines = raw_lines("second_moves.log")
a9_header = b"misere (9,4) deck Z cap=lemma rootcap=164 order=3 : P  nodes=67438 stored=67438 overwritten=0 hits=931 cpu=0.2s"
expected_a9_classes = (
    b"after move 1 (child 0), second moves that win for player 2: "
    b"[(0,2,-inf0)(1,0,+inf0)] "
    b"[(0,2,-inf0)(1,1,1)(1,0,+inf0)] "
    b"[(0,2,-inf0)(1,1,2)(1,0,+inf0)] "
    b"[(0,2,-inf0)(1,1,3)(1,0,+inf0)] "
    b"[(0,2,-inf0)(1,1,4)(1,0,+inf0)] "
    b"[(0,2,-inf0)(1,1,5)(1,0,+inf0)] "
    b"[(0,1,-inf0)(2,0,+inf0)] "
    b"[(0,1,-inf0)(1,1,1)(2,0,+inf0)] "
    b"[(0,1,-inf0)(1,1,2)(2,0,+inf0)]"
)
a9_indices = [i for i, ln in enumerate(sm_lines) if ln == a9_header]
assert len(a9_indices) == 1, f"expected unique a=9 header, found {len(a9_indices)}"
idx = a9_indices[0]
assert idx + 1 < len(sm_lines), "missing reply line immediately following a=9 header"
assert sm_lines[idx + 1] == expected_a9_classes, f"unexpected raw a=9 reply bytes: {sm_lines[idx + 1]!r}"
print("second_moves.log (esr): misere (9,4) all-Z exact 9 signed gap classes {-6..-1, 1..3} verified")

fn_lines = raw_lines("finite_normal65.log")
for deck in (b"F251", b"F252", b"F300"):
    expected_fn = (
        b"A=6 D=5 play=normal deck=" + deck + b" capmul=1 capadd=0 rootcap=251 : N  states=2142155 lookups=2144132"
    )
    assert fn_lines.count(expected_fn) == 1
print("finite_normal65.log (esg_v3): normal (6,5) F251, F252, F300 = N cross-check verified (all n >= 90 proved in Lean 4)")
print("ALL ARCHIVED CPP LOG CHECKS PASSED")
