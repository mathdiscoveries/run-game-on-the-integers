# A Card Game That Changes on the Integers: Monotonic Sequence Games on $\mathbb{N}$ and $\mathbb{Z}$

Pure-kernel Lean 4.35 + Mathlib formalization refuting the printed Section 6 expectation of Albert, Aldred, Atkinson, Handley, Holton, McCaughan, and Sagan (2009) for the monotonic sequence game on $\mathbb{N}$ and $\mathbb{Z}$ in both normal and misère play. Covers **4 of 5 headline main results unconditionally** (Theorems 1, 2, 3 and Proposition 4) plus the pure-kernel core of Proposition 5 (**93 of 101** extended grid cells including all $34/34$ $\mathbb{Q}$ cells and $6/9$ disagreements with $\mathbb{Q}$, complete all-$\mathbb{Z}$ second-move winning-reply classification for $a = 4 \dots 8$, and exact large-finite-deck theorems on $\mathrm{Fin}\,n$ for $n \ge 34$ and $n \ge 55$; `184` compared theorems in `Challenge.lean` / `Solution.lean`; `430/430` axiom-audited public declarations in the companion verification archive, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/run-game-on-the-integers
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Theorem 1 (`albert_et_al_2009_refuted_full`):** Misère $(5, 4)$ is a First-Player win (`N`) on $\mathbb{Q}$ and a Second-Player win (`P`) on both $\mathbb{Z}$ and $\mathbb{N}$, while normal $(6, 5)$ is `N` on $\mathbb{Q}$ and `P` on $\mathbb{Z}$.
- **Theorem 2 (`thm_normal65_complete`):** Normal $(6, 5)$ is `N` on $\mathbb{Q}$ and `P` on both $\mathbb{Z}$ and $\mathbb{N}$, with $\mathbb{N}$ proved unconditionally via Sharp Half-Lemma S (`MaxLeanKernel.lean`), cutting the exact cap from $251$ to $69$ and certifying an $873$-P-node sharded DAG.
- **Theorem 3 (`thm_misere64_complete`):** Misère $(6, 4)$ is `N` on $\mathbb{Q}$ and $\mathbb{N}$ (via smallest-card lifting `nat_misere_lift`) and `P` on $\mathbb{Z}$ ($107$-P-node DAG).
- **Proposition 4 (`prop_normal75_complete`):** Normal $(7, 5)$ is `N` on $\mathbb{Q}$ and $\mathbb{N}$ (via normal-play smallest-card lifting `nat_normal_lift`) and `P` on $\mathbb{Z}$ (via Lemma S).
- **Proposition 5 Lean core (`prop_grid_finite_lean_core`, `prop_second_moves_Z_4_to_8`, `prop_finite_decks_misere_54_64`):** `93/101` grid cells (including general analytic normal $(a, 3)$ on endpoint-free orders), exact all-$\mathbb{Z}$ winning second-move replies after opening $0$ for $a = 4 \dots 8$, and exact large-finite-deck theorems $\forall n \ge 34,\ \mathrm{MisereWin}\,5\,4\,(\mathrm{Fin}\,n)$ and $\forall n \ge 55,\ \mathrm{MisereWin}\,6\,4\,(\mathrm{Fin}\,n)$.

## Verification

```sh
lake build Challenge Solution
```

Outside Lean, $4$ of the remaining $8$ grid cells, the $320$-entry $n \le 20$ finite-deck table, and bounded $a = 9$ replies are settled by full-state Python, while the $4$ C++-only cells, all-$\mathbb{Z}$ $a = 9$ gap classes, and normal $(6, 5)$ on finite decks ($n \ge 251$) are supported by archived fingerprint-hashed C++ logs (without collision checks) in Section 4 of the companion version 2 preprint; Conjecture 6 (period-$4$ pattern on $\mathbb{Z}$ for $a \ge 12$) remains open. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Michael H. Albert, R. E. L. Aldred, M. D. Atkinson, C. C. Handley, D. A. Holton, D. J. McCaughan, Bruce E. Sagan**, *"Monotonic sequence games"* ([arXiv:math/0602630](https://arxiv.org/abs/math/0602630), [doi:10.1017/CBO9780511807251.016](https://doi.org/10.1017/CBO9780511807251.016)) — Games of No Chance 3, MSRI Publications 56 (2009), pp. 309-328. Establishes Lemma S (Proposition 7 and remark), finite-deck smallest-card lifting (Section 4.1), finite-chain gap capping (Proposition 6), Q outcomes for d <= 5 (Theorem 9), and the Section 6 expectation on N and Z answered in the negative by this formalization.
- **Frank Harary, Bruce E. Sagan, Douglas B. West**, *"Computer-aided analysis of monotonic sequence games"* ([https://zbmath.org/?q=Harary+Sagan+West+monotonic+sequence+games](https://zbmath.org/?q=Harary+Sagan+West+monotonic+sequence+games)) — Harary, Sagan, and West (1983) introduced the monotonic sequence game on finite decks (original journal host gated; bibliographic details and historical attribution verified via CORE abstract and Albert et al. 2009).
