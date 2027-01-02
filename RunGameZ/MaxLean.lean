/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.Main
public import RunGameZ.MaxLeanKernel
public import RunGameZ.ShardHelpers
public import RunGameZ.CertMisere64Z
public import RunGameZ.CertNormal65N
public import RunGameZ.CertQGrid
public import RunGameZ.CertFiniteDecks
public import RunGameZ.CertGridD3
public import RunGameZ.CertGridNormD3N
public import RunGameZ.CertGridSmallD4D5
public import RunGameZ.CertNormal74N
public import RunGameZ.CertNormal84N
public import RunGameZ.CertNormal103N
public import RunGameZ.CertMisere55Z
public import RunGameZ.CertMisere55N
public import RunGameZ.CertMisere74Z
public import RunGameZ.CertMisere84Z
public import RunGameZ.CertMisere74N
public import RunGameZ.CertSecondMoves54
public import RunGameZ.CertSecondMoves64

/-!
# Max-Lean Pure-Kernel Formalization Facade for `run-game-on-the-integers`

Upgrades `run-game-on-the-integers` from **1/5** to **4/5** complete pure-kernel Lean 4
main theorems (Theorems 1, 2, 3, and current preprint Proposition 4 — numbered Proposition 1
in earlier drafts — all proved in pure-kernel Lean 4, zero `sorry` outside `Challenge.lean`,
zero `native_decide`, standard 3 axioms only), plus **93/101** cells of current preprint
Proposition 5's extended outcome grid (numbered Proposition 2 in earlier drafts; extended
to 99/101 cells in `RunGameZ.PaperDraft6`; the 93 are 100% of `ℚ` [34/34] and `misere (a, 3)` [24/24],
100% of `normal (a, 3)` [24/24], 100% of `normal (a, 4)` [15/15], 100% of `normal (a, 5)` [9/9],
100% of `misere (5, 5)` [3/3], `misere (4..8, 4)` on `ℤ`, `misere (4..7, 4)` on `ℕ`, and
`misere (6, 5)` on `ℚ`), complete all-`ℤ` second-move reply classifications for misère `(a, 4)` after opening `0` (`a = 4..8`),
and exact large-finite-deck theorems `∀ n ≥ 34, MisereWin 5 4 (Fin n)` and
`∀ n ≥ 55, MisereWin 6 4 (Fin n)`.

Does NOT modify any core files in `RunGameZ/`.
-/

@[expose] public section

namespace RunGameZ

/-- **All 4 Headline Main Results (Theorems 1, 2, 3 & Proposition 4; early-draft Proposition 1) — 100% Pure-Kernel Lean 4**:
- Theorem 1 (`thm_misere54`): misère `(5, 4)` is N on `ℚ` and P on `ℤ, ℕ`; normal `(6, 5)` is N on `ℚ` and P on `ℤ`.
- Theorem 2 (`thm_normal65`): normal `(6, 5)` is N on `ℚ` and P on both `ℤ` and `ℕ`.
- Theorem 3 (`thm_misere64`): misère `(6, 4)` is N on `ℚ`, N on `ℕ`, and P on `ℤ`.
- Proposition 4 (`prop_normal75`; numbered Proposition 1 in earlier drafts): normal `(7, 5)` is N on `ℚ`, N on `ℕ`, and P on `ℤ`. -/
theorem all_4_headline_theorems_complete :
    ((MisereWin 5 4 ([] : List ℚ) ∧ MisereLoss 5 4 ([] : List ℤ) ∧ MisereLoss 5 4 ([] : List ℕ)) ∧
     (NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℤ))) ∧
    (NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℤ) ∧ NormalLoss 6 5 ([] : List ℕ)) ∧
    (MisereWin 6 4 ([] : List ℚ) ∧ MisereWin 6 4 ([] : List ℕ) ∧ MisereLoss 6 4 ([] : List ℤ)) ∧
    (NormalWin 7 5 ([] : List ℚ) ∧ NormalWin 7 5 ([] : List ℕ) ∧ NormalLoss 7 5 ([] : List ℤ)) :=
  ⟨albert_et_al_2009_refuted_full, thm_normal65_complete, thm_misere64_complete,
   prop_normal75_complete⟩

/-- **Proposition 5 (early-draft Proposition 2; `misere (a, 3)`, `3 ≤ a ≤ 10`) — 100% Pure-Kernel Lean 4 (all 24 cells)**:
First Player wins misère `(a, 3)` on `ℚ`, `ℕ`, and `ℤ` for every `3 ≤ a ≤ 10`. -/
theorem prop_grid_misere_d3_complete :
    (MisereWin 3 3 ([] : List ℚ) ∧ MisereWin 3 3 ([] : List ℕ) ∧ MisereWin 3 3 ([] : List ℤ)) ∧
    (MisereWin 4 3 ([] : List ℚ) ∧ MisereWin 4 3 ([] : List ℕ) ∧ MisereWin 4 3 ([] : List ℤ)) ∧
    (MisereWin 5 3 ([] : List ℚ) ∧ MisereWin 5 3 ([] : List ℕ) ∧ MisereWin 5 3 ([] : List ℤ)) ∧
    (MisereWin 6 3 ([] : List ℚ) ∧ MisereWin 6 3 ([] : List ℕ) ∧ MisereWin 6 3 ([] : List ℤ)) ∧
    (MisereWin 7 3 ([] : List ℚ) ∧ MisereWin 7 3 ([] : List ℕ) ∧ MisereWin 7 3 ([] : List ℤ)) ∧
    (MisereWin 8 3 ([] : List ℚ) ∧ MisereWin 8 3 ([] : List ℕ) ∧ MisereWin 8 3 ([] : List ℤ)) ∧
    (MisereWin 9 3 ([] : List ℚ) ∧ MisereWin 9 3 ([] : List ℕ) ∧ MisereWin 9 3 ([] : List ℤ)) ∧
    (MisereWin 10 3 ([] : List ℚ) ∧ MisereWin 10 3 ([] : List ℕ) ∧ MisereWin 10 3 ([] : List ℤ)) :=
  ⟨⟨misere_3_3_Q_first_wins, misere_3_3_N_first_wins, misere_3_3_Z_first_wins⟩,
   ⟨misere_4_3_Q_first_wins, misere_4_3_N_first_wins, misere_4_3_Z_first_wins⟩,
   ⟨misere_5_3_Q_first_wins, misere_5_3_N_first_wins, misere_5_3_Z_first_wins⟩,
   ⟨misere_6_3_Q_first_wins, misere_6_3_N_first_wins, misere_6_3_Z_first_wins⟩,
   ⟨misere_7_3_Q_first_wins, misere_7_3_N_first_wins, misere_7_3_Z_first_wins⟩,
   ⟨misere_8_3_Q_first_wins, misere_8_3_N_first_wins, misere_8_3_Z_first_wins⟩,
   ⟨misere_9_3_Q_first_wins, misere_9_3_N_first_wins, misere_9_3_Z_first_wins⟩,
   ⟨misere_10_3_Q_first_wins, misere_10_3_N_first_wins, misere_10_3_Z_first_wins⟩⟩

/-- **Proposition 5 (early-draft Proposition 2; `normal (a, 3)`, `3 ≤ a ≤ 10`) — 100% Pure-Kernel Lean 4 (all 24 cells)**:
Normal `(a, 3)` is N for odd `a` and P for even `a` on `ℚ`, `ℕ`, and `ℤ` for `3 ≤ a ≤ 10`. -/
theorem prop_grid_normal_d3_complete :
    (NormalWin 3 3 ([] : List ℚ) ∧ NormalWin 3 3 ([] : List ℕ) ∧ NormalWin 3 3 ([] : List ℤ)) ∧
    (NormalLoss 4 3 ([] : List ℚ) ∧ NormalLoss 4 3 ([] : List ℕ) ∧ NormalLoss 4 3 ([] : List ℤ)) ∧
    (NormalWin 5 3 ([] : List ℚ) ∧ NormalWin 5 3 ([] : List ℕ) ∧ NormalWin 5 3 ([] : List ℤ)) ∧
    (NormalLoss 6 3 ([] : List ℚ) ∧ NormalLoss 6 3 ([] : List ℕ) ∧ NormalLoss 6 3 ([] : List ℤ)) ∧
    (NormalWin 7 3 ([] : List ℚ) ∧ NormalWin 7 3 ([] : List ℕ) ∧ NormalWin 7 3 ([] : List ℤ)) ∧
    (NormalLoss 8 3 ([] : List ℚ) ∧ NormalLoss 8 3 ([] : List ℕ) ∧ NormalLoss 8 3 ([] : List ℤ)) ∧
    (NormalWin 9 3 ([] : List ℚ) ∧ NormalWin 9 3 ([] : List ℕ) ∧ NormalWin 9 3 ([] : List ℤ)) ∧
    (NormalLoss 10 3 ([] : List ℚ) ∧ NormalLoss 10 3 ([] : List ℕ) ∧ NormalLoss 10 3 ([] : List ℤ)) :=
  ⟨⟨normal_3_3_Q_first_wins, normal_3_3_N_first_wins, normal_3_3_Z_first_wins⟩,
   ⟨normal_4_3_Q_second_wins, normal_4_3_N_second_wins, normal_4_3_Z_second_wins⟩,
   ⟨normal_5_3_Q_first_wins, normal_5_3_N_first_wins, normal_5_3_Z_first_wins⟩,
   ⟨normal_6_3_Q_second_wins, normal_6_3_N_second_wins, normal_6_3_Z_second_wins⟩,
   ⟨normal_7_3_Q_first_wins, normal_7_3_N_first_wins, normal_7_3_Z_first_wins⟩,
   ⟨normal_8_3_Q_second_wins, normal_8_3_N_second_wins, normal_8_3_Z_second_wins⟩,
   ⟨normal_9_3_Q_first_wins, normal_9_3_N_first_wins, normal_9_3_Z_first_wins⟩,
   ⟨normal_10_3_Q_second_wins, normal_10_3_N_second_wins, normal_10_3_Z_second_wins⟩⟩

/-- **Proposition 5 (early-draft Proposition 2; `normal (a, 4)`, `4 ≤ a ≤ 8`) — 100% Pure-Kernel Lean 4 (all 15 cells)**:
First Player wins normal `(a, 4)` on `ℚ`, `ℕ`, and `ℤ` for every `4 ≤ a ≤ 8`. -/
theorem prop_grid_normal_d4_complete :
    (NormalWin 4 4 ([] : List ℚ) ∧ NormalWin 4 4 ([] : List ℕ) ∧ NormalWin 4 4 ([] : List ℤ)) ∧
    (NormalWin 5 4 ([] : List ℚ) ∧ NormalWin 5 4 ([] : List ℕ) ∧ NormalWin 5 4 ([] : List ℤ)) ∧
    (NormalWin 6 4 ([] : List ℚ) ∧ NormalWin 6 4 ([] : List ℕ) ∧ NormalWin 6 4 ([] : List ℤ)) ∧
    (NormalWin 7 4 ([] : List ℚ) ∧ NormalWin 7 4 ([] : List ℕ) ∧ NormalWin 7 4 ([] : List ℤ)) ∧
    (NormalWin 8 4 ([] : List ℚ) ∧ NormalWin 8 4 ([] : List ℕ) ∧ NormalWin 8 4 ([] : List ℤ)) :=
  ⟨⟨normal_4_4_Q_first_wins, normal_4_4_N_first_wins, normal_4_4_Z_first_wins⟩,
   ⟨normal_5_4_Q_first_wins, normal_5_4_N_first_wins, normal_5_4_Z_first_wins⟩,
   ⟨normal_6_4_Q_first_wins, normal_6_4_N_first_wins, normal_6_4_Z_first_wins⟩,
   ⟨normal_7_4_Q_first_wins, normal_7_4_N_first_wins, normal_7_4_Z_first_wins⟩,
   ⟨normal_8_4_Q_first_wins, normal_8_4_N_first_wins, normal_8_4_Z_first_wins⟩⟩

/-- **Proposition 5 (early-draft Proposition 2; `normal (a, 5)`, `5 ≤ a ≤ 7`) — 100% Pure-Kernel Lean 4 (all 9 cells)**:
`(5, 5)` is `N/N/N`, `(6, 5)` is `N/P/P`, and `(7, 5)` is `N/N/P` on `ℚ/ℕ/ℤ`. -/
theorem prop_grid_normal_d5_complete :
    (NormalWin 5 5 ([] : List ℚ) ∧ NormalWin 5 5 ([] : List ℕ) ∧ NormalWin 5 5 ([] : List ℤ)) ∧
    (NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℕ) ∧ NormalLoss 6 5 ([] : List ℤ)) ∧
    (NormalWin 7 5 ([] : List ℚ) ∧ NormalWin 7 5 ([] : List ℕ) ∧ NormalLoss 7 5 ([] : List ℤ)) :=
  ⟨⟨normal_5_5_Q_first_wins, normal_5_5_N_first_wins, normal_5_5_Z_first_wins⟩,
   ⟨normal_6_5_Q_first_wins, normal_6_5_N_second_wins, normal_6_5_Z_second_wins⟩,
   ⟨normal_7_5_Q_first_wins, normal_7_5_N_first_wins, normal_7_5_Z_second_wins⟩⟩

/-- **Proposition 5 (early-draft Proposition 2; `misere (a, 4)` & `misere (a, 5)` initial 21-cell block)**:
All 8 `ℚ` cells for `misere (4..11, 4)` and both `misere (5..6, 5)` on `ℚ`,
all 3 cells of `misere (5, 5)` (`N/N/N`), plus `misere (4..8, 4)` on `ℤ` (`N, P, P, N, N`)
and `misere (4..7, 4)` on `ℕ` (`N, P, N, N`). -/
theorem prop_grid_misere_d4_d5_proved :
    (MisereWin 4 4 ([] : List ℚ) ∧ MisereWin 5 4 ([] : List ℚ) ∧ MisereWin 6 4 ([] : List ℚ) ∧
     MisereWin 7 4 ([] : List ℚ) ∧ MisereWin 8 4 ([] : List ℚ) ∧ MisereWin 9 4 ([] : List ℚ) ∧
     MisereWin 10 4 ([] : List ℚ) ∧ MisereWin 11 4 ([] : List ℚ)) ∧
    (MisereWin 4 4 ([] : List ℤ) ∧ MisereLoss 5 4 ([] : List ℤ) ∧
     MisereLoss 6 4 ([] : List ℤ) ∧ MisereWin 7 4 ([] : List ℤ) ∧
     MisereWin 8 4 ([] : List ℤ)) ∧
    (MisereWin 4 4 ([] : List ℕ) ∧ MisereLoss 5 4 ([] : List ℕ) ∧
     MisereWin 6 4 ([] : List ℕ) ∧ MisereWin 7 4 ([] : List ℕ)) ∧
    (MisereWin 5 5 ([] : List ℚ) ∧ MisereWin 5 5 ([] : List ℕ) ∧ MisereWin 5 5 ([] : List ℤ) ∧
     MisereWin 6 5 ([] : List ℚ)) :=
  ⟨⟨misere_4_4_Q_first_wins, misere_5_4_Q_first_wins, misere_6_4_Q_first_wins,
    misere_7_4_Q_first_wins, misere_8_4_Q_first_wins, misere_9_4_Q_first_wins,
    misere_10_4_Q_first_wins, misere_11_4_Q_first_wins⟩,
   ⟨misere_4_4_Z_first_wins, misere_5_4_Z_second_wins,
    misere_6_4_Z_second_wins, misere_7_4_Z_first_wins, misere_8_4_Z_first_wins⟩,
   ⟨misere_4_4_N_first_wins, misere_5_4_N_second_wins,
    misere_6_4_N_first_wins, misere_7_4_N_first_wins⟩,
   ⟨misere_5_5_Q_first_wins, misere_5_5_N_first_wins, misere_5_5_Z_first_wins,
    misere_6_5_Q_first_wins⟩⟩

/-- **Exact Second-Move Winning Replies to `0` on `ℤ` in Misère `(a, 4)` (`a = 4, 5, 6, 7, 8`, for ALL `x ≠ 0`)**:
- `a = 4, 7, 8`: no reply `x ≠ 0` wins;
- `a = 5`: winning replies are the exact near cards `{-4, -3, -2, -1, 1, 2, 3}`;
- `a = 6`: winning replies flip completely to the far cards `x ≤ -6 ∨ 6 ≤ x`. -/
theorem prop_second_moves_Z_4_to_8 (x : ℤ) (hx : x ≠ 0) :
    MisereWin 4 4 ([0, x] : List ℤ) ∧
    ((x ∈ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereLoss 5 4 ([0, x] : List ℤ)) ∧
     (x ∉ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereWin 5 4 ([0, x] : List ℤ))) ∧
    (((x ≤ -6 ∨ 6 ≤ x) → MisereLoss 6 4 ([0, x] : List ℤ)) ∧
     (¬ (x ≤ -6 ∨ 6 ≤ x) → MisereWin 6 4 ([0, x] : List ℤ))) ∧
    MisereWin 7 4 ([0, x] : List ℤ) ∧
    MisereWin 8 4 ([0, x] : List ℤ) :=
  ⟨misere_4_4_Z_no_winning_reply x hx,
   misere_5_4_Z_winning_replies x hx,
   misere_6_4_Z_winning_replies x hx,
   misere_7_4_Z_no_winning_reply x hx,
   misere_8_4_Z_no_winning_reply x hx⟩

/-- **Eventual First-Player Wins on Large Finite Decks (`Fin n`)**:
For all `n ≥ 34`, First Player wins misère `(5, 4)` on `Fin n`;
for all `n ≥ 55`, First Player wins misère `(6, 4)` on `Fin n`.
(On `ℤ` both pairs are P-positions. On `ℕ` only `(5, 4)` is a P-position.) -/
theorem prop_finite_decks_misere_54_64 :
    (∀ n : ℕ, 34 ≤ n → MisereWin 5 4 ([] : List (Fin n))) ∧
    (∀ n : ℕ, 55 ≤ n → MisereWin 6 4 ([] : List (Fin n))) :=
  ⟨misere_5_4_fin_ge_34, misere_6_4_fin_ge_55⟩

end RunGameZ
