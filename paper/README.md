# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/archive-logs/esg_v3.cpp` | An independent implementation of the monotonic sequence game. | Sections 1, 4 | not run for this page |
| `paper/archive-logs/esr.cpp` | Solver for the monotonic sequence game of Harary, Sagan and West. | Sections 1, 4 | not run for this page |
| `paper/archive-logs/verify_cpp_logs.py` | Verify archived independent C++ solver logs (esg_v3.cpp and esr.cpp) for Proposition 5. | not named in the text | not run for this page |
| `paper/checks/check_solver.py` | Check rungame.py where the truth is known without the cap lemma. | Section 4 | not run for this page |
| `paper/checks/far.py` | Misere (a,4) on Z for larger a, by this folder's solver. | Sections 1, 4 | not run for this page |
| `paper/checks/outcomes.py` | Who wins the run game on Q, N and Z, by this folder's solver. | Section 4 | not run for this page |
| `paper/checks/rungame.py` | An exact solver for the run game (the monotonic sequence game). | not named in the text | not run for this page; used by `checks/check_solver.py`, `checks/far.py`, `checks/outcomes.py`, `checks/second_moves.py` |
| `paper/checks/second_moves.py` | Which second cards win for the second player, misere (a,4) on Z. | Section 4 | not run for this page |
| `paper/checks/style.py` | The figure style of the base-6 Lychrel explainer, shared here. | not named in the text | not run for this page; used by `checks/second_moves.py` |
| `paper/compute.py` | Hermetic exact replay of every computed number in the preprint. | Sections 1, 4, 7 | 18 s |
| `paper/figures/make_body_figures.py` | Render the body figure (winning replies and d = 4, 5 outcome subgrid) for run-game-on-the-integers. | not named in the text | 2 s |
| `paper/figures/make_hero_run_game_on_the_integers.py` | Render the 3-panel panoramic Page-1 hero figure for run-game-on-the-integers. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/recompute.py` | Standalone exact-arithmetic verification script for run-game-on-the-integers Draft 7. | Sections 4, 7 | not run for this page |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 5: Extended 101-cell outcome grid (9 recorded disagreements with Q: 8 in pure-kernel Lean 4, 1 in full-state Python, with the sole C++-only cell supported as matching Q; item (1) pure-kernel Lean 4 core proves 99 of 101 cells, 8 of 9 disagreements, all-Z winning second replies for a = 4..9, all 320 entries of the 1 <= n <= 20 3-valued misere table, and misere Fin n for n >= 34 and n >= 55 via prop_grid_finite_draft6_core, alongside base-1 normal-play stabilization normal_fin_ge_cap1_iff and normal (6, 5) on Fin n for all n >= 90, hence n >= 251, via Lemma 7 prop_finite_decks_complete; item (2) external search covers only the 2 remaining certificate-scale cells: misere (10, 4) on Z settled by full-state Python far.py and misere (11, 4) on Z supported by fingerprint-hashed C++ logs, with no Lean bridge covering item (2)) | The full claim relies on a certificate. Partial Lean result: `RunGameZ.prop_grid_finite_draft6_core`. Item (1): 99 of 101 grid cells, all-Z replies for a = 4..9, all 320 n <= 20 3-valued misere finite-deck entries, and misere Fin n (n >= 34, 55) proved unconditionally in Lean 4.35 pure kernel (4e879d017, RunGameZ.prop_grid_finite_draft6_core), alongside base-1 normal stabilization (RunGameZ.normal_fin_ge_cap1_iff) and normal (6, 5) on Fin n for all n >= 90, hence n >= 251 (Lemma 7, RunGameZ.prop_finite_decks_complete). Item (2) (external computation only, no Lean bridge): misere (10, 4) on Z settled by full-state Python far.py; misere (11, 4) on Z supported by fingerprint-hashed C++ memoized searches. | `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run (Standalone deterministic full-state-equality Python verifier discharging misere (8, 4) on N and independently cross-checking caps, the 10-line Section 1 box verbatim, finite decks, and Lean-proved outcomes.)<br>`paper/checks/outcomes.py`, not run for this page; no record of its output lies beside it (Archived deterministic full-state-equality Python solver discharging misere (9, 4) on N and Z and cross-checking 87 grid cells and Lemma S.)<br>`paper/checks/check_solver.py`, not run for this page; no record of its output lies beside it (Archived deterministic Python verifier discharging the 320-entry n <= 20 printed misere table and 112 unabstracted finite-deck cross-checks.)<br>`paper/checks/second_moves.py`, not run for this page; no record of its output lies beside it (Archived deterministic Python solver discharging misere (9, 4) winning second-move replies on [-10, 10] without 0 and cross-checking a = 4..8.)<br>`paper/checks/far.py`, not run for this page; no record of its output lies beside it (Archived full-state-equality Python solver discharging misere (10, 4) on Z.)<br>`paper/archive-logs/verify_cpp_logs.py`, not run for this page; `archive-logs/verify_cpp_logs.out` is what it printed in an earlier run (SHA-256-pinned verifier and bundled source/output record for the independent fingerprint-hashed C++ solver logs (esg_v3.cpp and esr.cpp) supporting misere (11, 4) on Z, the only cell that rests on C++ alone, and cross-checking cells, the nine a = 9 reply classes, and normal (6, 5) on F251/F252/F300, all proved in Lean.) |

The paper lists these external checks.

- `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run checks the hypothesis Full-state-equality Python block-cap search for misere (8, 4) on N (N, 104,941 positions), plus independent cross-checks of Sharp Half-Lemma S cap 69, two-sided SharpFin cap 90, finite decks misere (5, 4) at n = 34 (2,030 states) and misere (6, 4) at n = 55 (30,332 states), 56 unabstracted finite decks (n <= 7, 0 mismatches, with base-0 checked on the 28 misere decks), base-0 vs base-1 cap consistency, verbatim execution of the 10-line Section 1 Python box and hand case (3, 3), and Lemma S / lifting checks.
- `paper/checks/outcomes.py`, not run for this page; no record of its output lies beside it checks the hypothesis Full-state-equality Python block-cap search discharging misere (9, 4) on N (P, 2,216,805 positions) and Z (P, 226,386 positions), plus cross-checking 87 distinct grid cells, base-1 vs base-0 cap invariance (0 mismatches), and 12 Lemma S pairs (0 mismatches).
- `paper/checks/check_solver.py`, not run for this page; no record of its output lies beside it checks the hypothesis Full-state-equality Python verification of all 320 printed finite-deck misere entries (n <= 20, 0 mismatches against Albert et al. 2009), 112 unabstracted finite decks (n <= 8, 0 mismatches), 22 Q values, and 14 hand/mirror values (148 CPU-s).
- `paper/checks/second_moves.py`, not run for this page; no record of its output lies beside it checks the hypothesis Full-state-equality Python search of winning second-move replies to 0 in [-10, 10] without 0 for misere (a, 4) on Z (a = 4..9), discharging a = 9 replies {-6, ..., -1, 1, 2, 3} on [-10, 10] without 0 (226,386 positions) and cross-checking the Lean-proved a = 4..8 classification.
- `paper/checks/far.py`, not run for this page; no record of its output lies beside it checks the hypothesis Full-state-equality Python block-cap search discharging misere (10, 4) on Z (P, 6,197,202 positions, 416.5 CPU-s).
- `paper/archive-logs/verify_cpp_logs.py`, not run for this page; `archive-logs/verify_cpp_logs.out` is what it printed in an earlier run checks the hypothesis Bundled independent fingerprint-hashed C++ solver sources (esg_v3.cpp and esr.cpp; 64-bit hash memoization without full-state collision checks) and run logs supporting misere (6, 5) on N and Z (N, N; table_small.log), misere (10, 4) on N (N, 870,886 states; chain_a10d4mN.log), misere (11, 4) on Z (N, agreed by both independent C++ solvers esg_v3 and esr, 26,292,980 cumulative node visits across three esr runs), and all-Z a = 9 exact 9 signed winning gap-class replies {-6..-1, 1..3} (second_moves.log, esr, 67,438 root-search nodes followed by reply enumeration). Bundled finite_normal65.log (esg_v3, F251/F252/F300 = N) is retained solely as an independent cross-check of the pure-kernel Lean 4 theorem normal_6_5_fin_ge_90 / prop_finite_decks_complete (Lemma 7, all n >= 90). Misere (6, 5) on Q is proved directly in pure-kernel Lean 4 (CertQGrid.lean).

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `archive-logs/verify_cpp_logs.out`, `recompute.out`.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.
The programs in C++ need a C++ compiler.

A folder that the paper names is here inside `paper/`: `archive-logs/` is `paper/archive-logs/`, `data/` is `paper/data/`.

## Copies with changes

Read by `compute.py`:

- `data/cpp_review_chain_a11d4mZ.txt`: the original.
- `data/search_scope.out`: a copy; only the three counts per search used by the program are included. SHA-256 of the original: `53d20678776b961bc71ee7c867d9d5bea715053ff41e551869772c2f9a015f96`; of this copy: `427cba1ba40a4a1e50f07b78f2d539ba806315ad5992a50b7ef8a2c8efd45eb2`.

Read by `archive-logs/verify_cpp_logs.py`:

- `archive-logs/review_chain_a11d4mZ.log`: the original.

Programs supplied with changes:

- `compute.py`: a copy; the checksum and the grouping of rows refer to the published counts. SHA-256 of the original: `828f8faf03287f9243a2a7d44b3e0daffd8e226ec918f1e1d2e6bc9f44000a50`; of this copy: `9cfdcfa28a48be1f8c034ee6d4b2597e59d7500863da8f6bdae0f41e1627f8c0`.
- `archive-logs/esg_v3.cpp`: a copy; only the opening comment about the development of this solver has changed. SHA-256 of the original: `08723789177a5039dd1170874e94da50db1b24e7b86ad6461b552775476bbdc1`; of this copy: `9b2e8d92ef1088bd9cd00d91aedd0cc64adb1f18bbeae1e6ec59daefcb2aa86d`.
- `archive-logs/esr.cpp`: a copy; only the opening comment about the development of this solver has changed. SHA-256 of the original: `fb4a3c6bbf7ee0a7dde481e72c945840c80ddeab0e8b560ff944253a7928dcf7`; of this copy: `9330f4ae6ad509061b34ebe16493b268f4497224202fdd66bb23bb4a79be2bcc`.

These files belong to the edition 2027-01-01-v13 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2027-01-01-v14 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `78af41db3acc7939fe6964d7170b8e1151cb4957a92d2a762f93e56dd32b5ae1`; of this copy: `14dcd8f5ec0e45cc9f26bd0c029e4495caf7cc6c8ecf392141ce1063d2c0f519`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
