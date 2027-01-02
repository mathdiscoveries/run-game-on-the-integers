# `RunGameZ`: Monotonic Sequence / Run Game on `ℤ` and `ℕ` (Refuting Albert et al. 2009)

Unconditional Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization refuting the printed expectation of M. H. Albert, R. E. L. Aldred, M. D. Atkinson, C. C. Handley, D. A. Holton, D. J. McCaughan, and B. E. Sagan (*Monotonic sequence games*, *Games of No Chance 3*, MSRI Publ. 56, 2009, Section 6) that first-player wins on `ℚ` carry over to `ℤ` and `ℕ`.

Write-up and paper: https://mathdiscoveries.org/results/run-game-on-the-integers

## Main Results Formalized

For any linear order `[LinearOrder α]`, two players take turns appending an unused card `x ∉ r` to a row `r : List α`. The game terminates as soon as `r` contains a strictly increasing subsequence of length `a` (`HasIncRun a r`) or a strictly decreasing subsequence of length `d` (`HasDecRun d r`). In misère play (`MisereWin`, `MisereLoss`) completing a run loses; in normal play (`NormalWin`, `NormalLoss`) completing a run wins.

**Deck exhaustion.** On a finite order the unused cards can run out before any run is completed, and the predicates treat that case as follows. `MisereLoss a d r` holds whenever the player to move has no unused card that avoids completing a run, so in misère play a player facing an exhausted deck loses, exactly as a player whose every remaining card completes a run does. `NormalWin` needs an unused card and `NormalLoss` requires one (its `hne` field), so in normal play an exhausted non-terminal row is neither a win nor a loss. For example, with `a = d = 3` on `Fin 1`, after the only card is played the row `[0]` satisfies `MisereLoss` but neither `NormalWin` nor `NormalLoss`. This is why `normal_determinacy` assumes `[Infinite α]`. For finite decks where exhaustion is tracked explicitly as a draw (as in the `n ≤ 20` table), `FiniteTable3Val.lean` introduces three-valued predicates `Misere3Win`, `Misere3Loss`, and `Misere3Draw` (which classify an exhausted non-terminal row as a draw), and proves `misere3_iff_misere_of_card_ge` showing that for positive run lengths (`1 ≤ a`, `1 ≤ d`) on any finite linear order with `(a - 1) * (d - 1) + 1 ≤ Fintype.card α`, they agree with `MisereWin` and `MisereLoss` on every duplicate-free nonterminal row `r` (`r.Nodup` and `¬ IsTerminal a d r`). On an infinite order the deck never runs out, and on `Fin n` with `n ≥ (a - 1) * (d - 1) + 1` it cannot run out before a run is completed, because by Erdős–Szekeres (`erdos_szekeres_run`) every row longer than `(a - 1) * (d - 1)` is terminal. The results on `ℚ`, `ℤ`, `ℕ` and the large finite-deck theorems (`n ≥ 34`, `n ≥ 55`, `n ≥ 90`, `n ≥ 251`) are therefore unaffected by this convention.

1. **General Theory (`RunGameZ/Defs.lean`)**:
   - **Erdős–Szekeres termination (`erdos_szekeres_run`)**: any `Nodup` row `r` with `(a - 1) * (d - 1) < r.length` (for `1 ≤ a, 1 ≤ d`) satisfies `IsTerminal a d r`.
   - **Exclusivity and determinacy**: `misere_not_both`, `misere_determinacy`, `misereLoss_iff_not_misereWin`, `normal_not_both`, `normal_determinacy`, `normalLoss_iff_not_normalWin`. Misère determinacy holds on every linear order; normal determinacy (`normal_determinacy`) assumes `[Infinite α]` and is stated only for infinite orders.
   - **Card-label update laws**: `incEnd_append_singleton`, `decEnd_append_singleton`, and `isTerminal_append_singleton_iff`.
   - **Lemma S** (`normal_iff_misere_of_noMinMax`, `normal_iff_misere_nil`): on any nonempty linear order without endpoints (covering both `ℤ` and `ℚ`) and all `2 ≤ a, 2 ≤ d`, the position-level theorem `normal_iff_misere_of_noMinMax` proves that normal play `(a, d)` and misère play `(a - 1, d - 1)` have the exact same winner and loser from any duplicate-free row `r` (`r.Nodup`) that is nonterminal for the reduced game `(a - 1, d - 1)` (`¬ IsTerminal (a - 1) (d - 1) r`); the empty-row specialization `normal_iff_misere_nil` yields the equivalence from `[]`.
   - **Smallest-card lifting on `ℕ` (`nat_misere_lift`, adapted from the finite normal-play argument in Albert et al. §4.1)**: if Second Player wins misère `(a, d)` on `ℕ` (`1 ≤ a, 2 ≤ d`), then First Player wins misère `(a + 1, d)` on `ℕ` by opening with `0`.
   - **Hand case `(3, 3)`**: `misere_3_3_Z_first_wins`, `misere_3_3_Z_0_1_neg1_all_term`, and `misere_3_3_Q_0_1_neg1_half_safe`.

2. **Dense-Order Abstraction & `ℚ` Outcomes (`RunGameZ/DenseGame.lean`)**:
   - Exact dense-fiber bisimulation (`fiber_dense_split`, `matchesQ_append`, `denseCert_sound`) for any nonempty dense linear order without endpoints.
   - Pure-kernel verification of the 20-node winning-strategy DAG `certQ_5_4` (6 P-nodes, 14 N-nodes), proving:
     - `misere_5_4_Q_first_wins : MisereWin 5 4 ([] : List ℚ)`
     - `normal_6_5_Q_first_wins : NormalWin 6 5 ([] : List ℚ)` (via Lemma S).

3. **Locally Finite Block Bisimulation & `ℤ` / `ℕ` Outcomes (`RunGameZ/BlockGame.lean`, `CertZ.lean`, `CertN.lean`)**:
   - Exact cap function `cap a d f g = Nat.choose ((a - f - 1) + (d - g - 1)) (a - f - 1) - 1` on live labels `f + 1 < a ∧ g + 1 < d` (`0` on dead labels) with proved live-label recurrence `cap_recurrence` (`f + 1 < a`, `g + 1 < d`) and monotonicity `cap_anti`.
   - Unconditional forward and backward bisimulation (`SizeMatches.union`, `SizeMatches.split_of_mem`, `SizeMatches.exists_split`, `matches_stepBlock`, `matches_append_forward`, `matches_append_backward`, `blockCert_sound`) on any nonempty locally finite linear order, where the forward step covers each safe append to a nonterminal row and the backward step covers each admissible split of a block present in the position matched by a nonterminal row — proving Albert et al.'s Proposition 6 cap reduction extended to infinite ends directly inside Lean without any external cap assumptions.
   - Pure-kernel verification of the 198-node Second-Player strategy DAG `certZ_5_4` (36 P-nodes, 162 N-nodes) on `ℤ` and the 378-node Second-Player strategy DAG `certN_5_4` (80 P-nodes, 298 N-nodes) on `ℕ`, proving:
     - `misere_5_4_Z_second_wins : MisereLoss 5 4 ([] : List ℤ)` (`not_misere_5_4_Z_first_wins`)
     - `normal_6_5_Z_second_wins : NormalLoss 6 5 ([] : List ℤ)` (`not_normal_6_5_Z_first_wins`, via Lemma S)
     - `misere_5_4_N_second_wins : MisereLoss 5 4 ([] : List ℕ)` (`not_misere_5_4_N_first_wins`)
     - `misere_6_4_N_first_wins : MisereWin 6 4 ([] : List ℕ)` (via `nat_misere_lift`).

4. **Headline Refutation Theorems (`RunGameZ/Main.lean`)**:
   - `albert_et_al_2009_refuted`:
     `(MisereWin 5 4 ([] : List ℚ) ∧ ¬ MisereWin 5 4 ([] : List ℤ)) ∧ (NormalWin 6 5 ([] : List ℚ) ∧ ¬ NormalWin 6 5 ([] : List ℤ))`
   - `albert_et_al_2009_refuted_full`:
     `(MisereWin 5 4 ([] : List ℚ) ∧ MisereLoss 5 4 ([] : List ℤ) ∧ MisereLoss 5 4 ([] : List ℕ)) ∧ (NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℤ))`
   - `misere_5_4_and_6_4_N_contrast`:
     `MisereLoss 5 4 ([] : List ℕ) ∧ MisereWin 6 4 ([] : List ℕ)`

## File Layout

- `Challenge.lean` — Palomar Comparator challenge interface stating all `240` compared theorems (with intentional `sorry` placeholders).
- `Solution.lean` publicly imports `RunGameZ.PaperDraft2` and `RunGameZ.PaperDraft6`, bringing in proofs of all 240 compared theorems without `sorry`.
- `RunGameZ.lean` — Root library re-exporting all core, certificate, and paper-interface modules.
- `RunGameZ/Defs.lean` — Faithful game rules on any linear order, card-label laws, Erdős–Szekeres, determinacy, Lemma S, smallest-card lifting on `ℕ`, and hand case `(3, 3)`.
- `RunGameZ/DenseGame.lean` — Dense-order bisimulation, verified 20-node `ℚ` certificate `certQ_5_4`, `misere_5_4_Q_first_wins`, and `normal_6_5_Q_first_wins`.
- `RunGameZ/BlockGame.lean` — Exact cap recurrence, locally finite block bisimulation (`Matches`, `SizeMatches`), `blockCert_sound`, and empty-row realizations for `ℤ` and `ℕ`.
- `RunGameZ/CertZ.lean` — Verified 198-node `ℤ` strategy DAG `certZ_5_4`, `misere_5_4_Z_second_wins`, and `normal_6_5_Z_second_wins`.
- `RunGameZ/CertN.lean` — Verified 378-node `ℕ` strategy DAG `certN_5_4`, `misere_5_4_N_second_wins`, and `misere_6_4_N_first_wins`.
- `RunGameZ/Main.lean` — Combined headline refutation theorems (`albert_et_al_2009_refuted`, `albert_et_al_2009_refuted_full`, `misere_5_4_and_6_4_N_contrast`).
- `RunGameZ/MaxLeanKernel.lean`, `RunGameZ/FastMisereKernel.lean`, `RunGameZ/FiniteTable3Val.lean`, `RunGameZ/MaxLean.lean`, `RunGameZ/NormalBase1.lean`, `RunGameZ/SharpFinKernel.lean`, `RunGameZ/PaperDraft2.lean`, `RunGameZ/PaperDraft6.lean`, and sharded `RunGameZ/Cert*.lean` modules — Sharp Half-Lemma S, fast `capFn` pure-kernel misère checker, three-valued finite-deck misère engine (`Misere3Win`/`Misere3Loss`/`Misere3Draw`), unconditional base-1 normal-play root-cap bisimulation (`cap1`, `Base1Equiv`, `MatchesBase1`, `normal_fin_ge_cap1_equiv`, `normal_6_5_fin_ge_251_iff`), two-sided `SharpFin` finite-deck reduction (`capSF 6 5 0 0 = 90`, `CertNormal65Fin*.lean`), extended `99/101` grid certificates, all-`ℤ` second-move replies for misère `(a, 4)` after opening `0` (`a = 4..9`), complete `320`-entry `n ≤ 20` three-valued finite-deck table, and large finite-deck theorems (`Fin n` for `n ≥ 34`, `n ≥ 55`, `n ≥ 90`, `n ≥ 251`).
- `RunGameZ/Sanity.lean` — Standalone hypothesis-satisfiability witnesses and definition sanity checks (`139` public test/witness theorems, intentionally separate from `Verify.lean`).
- `RunGameZ/Verify.lean` — Kernel axiom audit (`#print axioms`) on the `1,010` explicitly listed public library theorems and lemmas (excluding the `139` public test/witness theorems in `RunGameZ/Sanity.lean`); `RunGameZ/VerifyDraft2.lean` preserves the `507` explicitly queried public theorems and lemmas of the `RunGameZ.PaperDraft2` interface.
- `RunGameZ/receipt.json` — Fail-closed kernel verification receipt for `Verify.lean`.

## Theorem-to-Lean Mapping

| English statement | Lean declaration | File |
|---|---|---|
| Rising/falling run predicates & terminal position on any linear order | `RunGameZ.HasIncRun`, `HasDecRun`, `IsTerminal` | `Defs.lean` |
| Exact card label `(f, g)` & append update laws | `RunGameZ.incEnd`, `decEnd`, `incEnd_append_singleton`, `decEnd_append_singleton`, `isTerminal_append_singleton_iff` | `Defs.lean` |
| **Erdős–Szekeres termination**: `(a - 1) * (d - 1) < r.length → IsTerminal a d r` (`1 ≤ a, 1 ≤ d`, `r.Nodup`) | `RunGameZ.erdos_szekeres_run` | `Defs.lean` |
| Misère & normal winning/losing predicates, exclusivity, and determinacy | `RunGameZ.MisereWin`, `MisereLoss`, `misere_not_both`, `misere_determinacy`, `NormalWin`, `NormalLoss`, `normal_not_both`, `normal_determinacy` | `Defs.lean` |
| **Lemma S** (Albert et al. 2009): normal `(a, d)` ↔ misère `(a - 1, d - 1)` on a nonempty endpoint-free linear order (`2 ≤ a, 2 ≤ d`), position-level for `Nodup` `(a - 1, d - 1)`-nonterminal rows and empty-row specialization | `RunGameZ.normal_iff_misere_of_noMinMax`, `normal_iff_misere_nil` | `Defs.lean` |
| **Smallest-card lifting on `ℕ`** (adapted from the finite normal-play argument in Albert et al. §4.1): `P` at `(a, d)` ⇒ `N` at `(a + 1, d)` (`1 ≤ a, 2 ≤ d`) | `RunGameZ.nat_misere_lift` | `Defs.lean` |
| **Hand case `(3, 3)`**: First Player wins on `ℤ`; `[0, 1, -1]` traps `ℤ` while `1/2` survives on `ℚ` | `RunGameZ.misere_3_3_Z_first_wins`, `misere_3_3_Z_0_1_neg1_all_term`, `misere_3_3_Q_0_1_neg1_half_safe` | `Defs.lean` |
| Dense-order bisimulation & strategy DAG soundness | `RunGameZ.fiber_dense_split`, `matchesQ_append`, `denseCert_sound` | `DenseGame.lean` |
| **Misère `(5, 4)` and normal `(6, 5)` on `ℚ` are First-Player wins (`N`)** | `RunGameZ.misere_5_4_Q_first_wins`, `normal_6_5_Q_first_wins` | `DenseGame.lean` |
| Exact cap recurrence `C(f, g) = C(f+1, g) + C(f, g+1) + 1` on live labels (`f + 1 < a`, `g + 1 < d`) and monotonicity | `RunGameZ.cap`, `cap_recurrence`, `cap_anti` | `BlockGame.lean` |
| Unconditional locally finite block bisimulation for safe moves from nonterminal rows (Albert et al. Prop. 6 + infinite ends) | `RunGameZ.SizeMatches.union`, `SizeMatches.split_of_mem`, `SizeMatches.exists_split`, `matches_stepBlock`, `matches_append_forward`, `matches_append_backward`, `blockCert_sound` | `BlockGame.lean` |
| **Misère `(5, 4)` and normal `(6, 5)` on `ℤ` are Second-Player wins (`P`)** | `RunGameZ.misere_5_4_Z_second_wins`, `not_misere_5_4_Z_first_wins`, `normal_6_5_Z_second_wins`, `not_normal_6_5_Z_first_wins` | `CertZ.lean` |
| **Misère `(5, 4)` on `ℕ` is `P`, and misère `(6, 4)` on `ℕ` is `N`** | `RunGameZ.misere_5_4_N_second_wins`, `not_misere_5_4_N_first_wins`, `misere_6_4_N_first_wins` | `CertN.lean` |
| **Albert et al. (2009) Refutation** | `RunGameZ.albert_et_al_2009_refuted`, `albert_et_al_2009_refuted_full`, `misere_5_4_and_6_4_N_contrast` | `Main.lean` |

## Trust Boundary

- **Axioms**: Each of the 1,010 declarations explicitly listed in `RunGameZ/Verify.lean` (public theorems and lemmas of the library modules; the 139 test and witness theorems of `RunGameZ/Sanity.lean` are not queried) depends ONLY on Lean 4's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`) — or fewer for purely constructive/decidable lemmas. Zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`/`implemented_by`/`@[extern]`, and zero `native_decide` (`Lean.ofReduceBool` and `Lean.trustCompiler` are absent).
- **Zero unproved cap assumptions**: Unlike the external Python/C++ solvers, the Lean proof does NOT assume Albert et al.'s Proposition 6 cap lemma as an axiom or parameter. Both forward and backward bisimulations for `cap a d f g` (including finite, `lowInf`, `highInf`, and `bothInf` blocks), the base-1 normal-play bisimulation (`cap1 a d f g`, `Base1Equiv`, `MatchesBase1`), and the two-sided finite-deck reduction (`capSF a d f g`, `MatchesSharpFin`) are proved unconditionally inside `BlockGame.lean`, `NormalBase1.lean`, and `SharpFinKernel.lean`, and all strategy DAGs are checked by pure kernel reduction (`decide` or `rfl`).
- **Scope note**: The core modules formalize the refutation theorems (`misere (5, 4)` on `ℚ`, `ℤ`, `ℕ`; `normal (6, 5)` on `ℚ`, `ℤ`; `misere (6, 4)` on `ℕ`; Lemma S; smallest-card lift; Erdős–Szekeres; and `(3, 3)` hand case). The higher computed cases `normal (6, 5)` on `ℕ` (`thm_normal65_complete`), `misere (6, 4)` on `ℤ` (`thm_misere64_complete`), `normal (7, 5)` on `ℤ` (`prop_normal75_complete`), `normal (6, 5)` on `Fin n` (`n ≥ 90`, hence `n ≥ 251`, `CertNormal65Fin.lean`), general base-1 finite-deck stabilization (`NormalBase1.lean`), the extended `99/101` grid (`CertMisere84N`, `CertMisere65Z`, `CertMisere65N`, `CertMisere94Z`, `CertMisere94N` + `10_4_N` lift), all-`ℤ` second-move replies for misère `(a, 4)` after opening `0` (`a = 4..9`, `CertSecondMoves94`), and the complete `320`-entry `n ≤ 20` three-valued finite-deck table (`CertFin3Table20`) are proved in the certificate and bisimulation modules imported by `RunGameZ`, and are among the `240` compared theorems in `comparator.json`. Outside this library: only `2` of the `101` grid cells remain unformalized (`misere (10, 4)` on `ℤ` is settled by full-state Python search, with a pruned `P`-only DAG of `324,524` `P`-nodes and `9,460,009` edges; `misere (11, 4)` on `ℤ`, whose exact search exceeded `45,408,256` states / `900.2s` on a cloud VM, is supported only as computational evidence by archived fingerprint-hashed C++ logs without collision checks); and the period-4 conjecture for `d = 4` (Conjecture 6, `a ≥ 12`) remains open.
