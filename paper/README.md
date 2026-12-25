# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/archive-logs/esg_v3.cpp` | esg.cpp - the monotonic sequence (Erdos-Szekeres) game. | Sections 1, 4 | not run for this page |
| `paper/archive-logs/esr.cpp` | esr.cpp -- a separate solver for the monotonic sequence game (Harary-Sagan-West). | Sections 1, 4 | not run for this page |
| `paper/archive-logs/verify_cpp_logs.py` | Verify archived independent C++ solver logs (esg_v3.cpp and esr.cpp) for Proposition 5. | not named in the text | not run for this page |
| `paper/checks/check_solver.py` | Check rungame.py where the truth is known without the cap lemma. | Section 4 | not run for this page |
| `paper/checks/far.py` | Misere (a,4) on Z for larger a, by this folder's solver. | Sections 1, 4 | not run for this page |
| `paper/checks/outcomes.py` | Who wins the run game on Q, N and Z, by this folder's solver. | Section 4 | not run for this page |
| `paper/checks/second_moves.py` | Which second cards win for the second player, misere (a,4) on Z. | Section 4 | not run for this page |
| `paper/compute.py` | Hermetic exact replay of every computed number in the preprint. | Sections 1, 4, 7 | 48 s |
| `paper/figures/make_body_figures.py` | Render the body figure (winning replies and d = 4, 5 outcome subgrid) for run-game-on-the-integers Draft 5. | not named in the text | 19 s |
| `paper/figures/make_hero_run_game_on_the_integers.py` | Render the 3-panel panoramic Page-1 hero figure for run-game-on-the-integers. | not named in the text | 6 s |
| `paper/recompute.py` | Standalone exact-arithmetic verification script for run-game-on-the-integers Draft 6. | Sections 4, 7 | not run for this page |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Prop. 5: Extended 101-cell outcome grid (9 recorded disagreements with Q: 8 in pure-kernel Lean 4, 1 in full-state Python, with the sole C++-only cell supported as matching Q; item (1) pure-kernel Lean 4 core proves 99 of 101 cells, 8 of 9 disagreements, all-Z winning second replies for a = 4..9, all 320 entries of the 1 <= n <= 20 3-valued misere table, and misere Fin n for n >= 34 and n >= 55 via prop_grid_finite_draft6_core, alongside base-1 normal-play stabilization normal_fin_ge_cap1_iff and normal (6, 5) on Fin n for all n >= 90, hence n >= 251, via Lemma 7 prop_finite_decks_complete; item (2) external search covers only the 2 remaining certificate-scale cells: misere (10, 4) on Z settled by full-state Python far.py and misere (11, 4) on Z supported by fingerprint-hashed C++ logs, with no Lean bridge covering item (2)) | by the program, not in Lean | `paper/recompute.py`, `paper/checks/outcomes.py`, `paper/checks/check_solver.py`, `paper/checks/second_moves.py`, `paper/checks/far.py`, `paper/archive-logs/verify_cpp_logs.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `archive-logs/verify_cpp_logs.out`, `recompute.out`.
They need Python 3 and matplotlib.
The programs in C need a C compiler.

## Copies with changes

Read by `compute.py`:

- `data/cpp_review_chain_a11d4mZ.txt`: the original.

Read by `archive-logs/verify_cpp_logs.py`:

- `archive-logs/review_chain_a11d4mZ.log`: the original.

Programs of which more than a comment is changed:

- `compute.py`: a copy; the counts of our literature searches are typed in, because our search records are not public; the line `sha256_search_scope.out` in `numbers.json` is printed for that private record, and this copy does not check it. SHA-256 of the original: `1752b3f55327c2780d7a387755bda12e4bd9de2e9e8cd157dfa152d158ed286b`; of this copy: `f288a744169e94cdf2ca1b00b6f31dc50a841aef90f8deddffc8edc6fcdb4c7a`.

## What was run again, and what was not

On 25 December 2026, on a Linux machine:

- `compute.py`, `recompute.py` and the four long checks `checks/check_solver.py`, `checks/outcomes.py`, `checks/second_moves.py` and `checks/far.py` ran in full. All outcomes and counts equal the recorded ones; only the printed processor times differ. The longest took 878 seconds.
- Of the 101 cells of Proposition 5, 99 are proved in Lean. The misere game (10,4) on the integers rests on `checks/far.py`.
- The misere game (11,4) on the integers rests on the recorded runs of the two C++ programs in `archive-logs/`. Smaller games with both programs gave the recorded numbers. The programs compare 64-bit hashes without a check for collisions.
- Both programs also ran that game from the start (`esg_v3 11 4 m Z -o 0` and `esr -a 11 -d 4 -p m -k Z -o 3 -b 26`) and again give a win for the first player. The state counts of one uninterrupted run differ from the recorded counts, which come from runs resumed from saved states. For the normal game (6,5) `esg_v3` needs `-o 0` to give the recorded count.

These files belong to the edition 2026-12-21-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `archive-logs/esg_v3.cpp`: only comments differ. SHA-256 of the original: `08723789177a5039dd1170874e94da50db1b24e7b86ad6461b552775476bbdc1`; of this copy: `c89e1a707e08a02b935e7233fea1a8a977699f6aa444c090b0d6d238a6fc6819`.
- `archive-logs/esr.cpp`: only comments differ. SHA-256 of the original: `fb4a3c6bbf7ee0a7dde481e72c945840c80ddeab0e8b560ff944253a7928dcf7`; of this copy: `80ecafc4d27294581e3e796a9dcb65c1f7f0a89257d37fe47a454f17a2071856`.
- `checks/rungame.py`: only comments differ. SHA-256 of the original: `08b9e3e0d9eb616cac367819285438418f8caec63369ff484bdebf6fd41d9a09`; of this copy: `6729672689351313fb77e8b0a7f9cd8e69f4ec9292c89d64db3074700ea61055`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `739e14b2a5e622f6310c30544b9fc88fa7bae703481317380307694c3e93d37c`; of this copy: `60ebee8b33d67ba391cb37ecd115949f51bb547350bd79be6ee91e553455d263`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
