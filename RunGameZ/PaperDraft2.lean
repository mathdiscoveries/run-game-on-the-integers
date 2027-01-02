/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.Defs
public import RunGameZ.DenseGame
public import RunGameZ.BlockGame
public import RunGameZ.CertZ
public import RunGameZ.CertN
public import RunGameZ.Main
public import RunGameZ.MaxLean
public import RunGameZ.NormalBase1
public import RunGameZ.SharpFinKernel
public import RunGameZ.CertNormal65Fin

/-!
# Version 2 Headline Alignment Bundle for `RunGameZ`

Additive pure-kernel facade from the earlier Draft 2/3 edition bundling the initial
93/101 Lean-proved core of current preprint Proposition 5 (numbered Proposition 2 in
earlier drafts; `prop_grid_finite_lean_core`, later extended to 99/101 cells in
`RunGameZ.PaperDraft6`). This module has 93/101 extended outcome-grid cells, all-`ℤ` second-move
winning-reply classification for misère `(a, 4)` after opening `0` (`a = 4..8`), and exact large-finite-deck theorems
`∀ n ≥ 34, MisereWin 5 4 (Fin n)` and `∀ n ≥ 55, MisereWin 6 4 (Fin n)`, alongside
the 4 complete pure-kernel main results (`albert_et_al_2009_refuted_full`,
`thm_normal65_complete`, `thm_misere64_complete`, `prop_normal75_complete`).

All core files in `RunGameZ/` remain untouched.
-/

@[expose] public section

namespace RunGameZ

/-- **Proposition 5 Initial 93/101 Lean Core (early-draft Proposition 2; `prop_grid_finite_lean_core`) — 100% Pure-Kernel Lean 4**:
Bundles all 93/101 pure-kernel grid cells (all 24 `misere (3..10, 3)`, all 24
`normal (3..10, 3)`, all 15 `normal (4..8, 4)`, all 9 `normal (5..7, 5)`, all 8
`misere (4..11, 4)` on `ℚ`, `misere (4..8, 4)` on `ℤ`, `misere (4..7, 4)` on `ℕ`,
all 3 `misere (5, 5)`, and `misere (6, 5)` on `ℚ`; including 34/34 `ℚ` cells and
6 Lean-proved disagreements with `ℚ`), the complete all-`ℤ` second-move winning-reply
classification after opening `0` for `misere (a, 4)` (`a = 4..8`), and the exact
large-finite-deck theorems `∀ n ≥ 34, MisereWin 5 4 (Fin n)` and
`∀ n ≥ 55, MisereWin 6 4 (Fin n)`. -/
theorem prop_grid_finite_lean_core :
    ((MisereWin 3 3 ([] : List ℚ) ∧ MisereWin 3 3 ([] : List ℕ) ∧ MisereWin 3 3 ([] : List ℤ)) ∧
     (MisereWin 4 3 ([] : List ℚ) ∧ MisereWin 4 3 ([] : List ℕ) ∧ MisereWin 4 3 ([] : List ℤ)) ∧
     (MisereWin 5 3 ([] : List ℚ) ∧ MisereWin 5 3 ([] : List ℕ) ∧ MisereWin 5 3 ([] : List ℤ)) ∧
     (MisereWin 6 3 ([] : List ℚ) ∧ MisereWin 6 3 ([] : List ℕ) ∧ MisereWin 6 3 ([] : List ℤ)) ∧
     (MisereWin 7 3 ([] : List ℚ) ∧ MisereWin 7 3 ([] : List ℕ) ∧ MisereWin 7 3 ([] : List ℤ)) ∧
     (MisereWin 8 3 ([] : List ℚ) ∧ MisereWin 8 3 ([] : List ℕ) ∧ MisereWin 8 3 ([] : List ℤ)) ∧
     (MisereWin 9 3 ([] : List ℚ) ∧ MisereWin 9 3 ([] : List ℕ) ∧ MisereWin 9 3 ([] : List ℤ)) ∧
     (MisereWin 10 3 ([] : List ℚ) ∧ MisereWin 10 3 ([] : List ℕ) ∧ MisereWin 10 3 ([] : List ℤ))) ∧
    ((NormalWin 3 3 ([] : List ℚ) ∧ NormalWin 3 3 ([] : List ℕ) ∧ NormalWin 3 3 ([] : List ℤ)) ∧
     (NormalLoss 4 3 ([] : List ℚ) ∧ NormalLoss 4 3 ([] : List ℕ) ∧ NormalLoss 4 3 ([] : List ℤ)) ∧
     (NormalWin 5 3 ([] : List ℚ) ∧ NormalWin 5 3 ([] : List ℕ) ∧ NormalWin 5 3 ([] : List ℤ)) ∧
     (NormalLoss 6 3 ([] : List ℚ) ∧ NormalLoss 6 3 ([] : List ℕ) ∧ NormalLoss 6 3 ([] : List ℤ)) ∧
     (NormalWin 7 3 ([] : List ℚ) ∧ NormalWin 7 3 ([] : List ℕ) ∧ NormalWin 7 3 ([] : List ℤ)) ∧
     (NormalLoss 8 3 ([] : List ℚ) ∧ NormalLoss 8 3 ([] : List ℕ) ∧ NormalLoss 8 3 ([] : List ℤ)) ∧
     (NormalWin 9 3 ([] : List ℚ) ∧ NormalWin 9 3 ([] : List ℕ) ∧ NormalWin 9 3 ([] : List ℤ)) ∧
     (NormalLoss 10 3 ([] : List ℚ) ∧ NormalLoss 10 3 ([] : List ℕ) ∧ NormalLoss 10 3 ([] : List ℤ))) ∧
    ((NormalWin 4 4 ([] : List ℚ) ∧ NormalWin 4 4 ([] : List ℕ) ∧ NormalWin 4 4 ([] : List ℤ)) ∧
     (NormalWin 5 4 ([] : List ℚ) ∧ NormalWin 5 4 ([] : List ℕ) ∧ NormalWin 5 4 ([] : List ℤ)) ∧
     (NormalWin 6 4 ([] : List ℚ) ∧ NormalWin 6 4 ([] : List ℕ) ∧ NormalWin 6 4 ([] : List ℤ)) ∧
     (NormalWin 7 4 ([] : List ℚ) ∧ NormalWin 7 4 ([] : List ℕ) ∧ NormalWin 7 4 ([] : List ℤ)) ∧
     (NormalWin 8 4 ([] : List ℚ) ∧ NormalWin 8 4 ([] : List ℕ) ∧ NormalWin 8 4 ([] : List ℤ))) ∧
    ((NormalWin 5 5 ([] : List ℚ) ∧ NormalWin 5 5 ([] : List ℕ) ∧ NormalWin 5 5 ([] : List ℤ)) ∧
     (NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℕ) ∧ NormalLoss 6 5 ([] : List ℤ)) ∧
     (NormalWin 7 5 ([] : List ℚ) ∧ NormalWin 7 5 ([] : List ℕ) ∧ NormalLoss 7 5 ([] : List ℤ))) ∧
    ((MisereWin 4 4 ([] : List ℚ) ∧ MisereWin 5 4 ([] : List ℚ) ∧ MisereWin 6 4 ([] : List ℚ) ∧
      MisereWin 7 4 ([] : List ℚ) ∧ MisereWin 8 4 ([] : List ℚ) ∧ MisereWin 9 4 ([] : List ℚ) ∧
      MisereWin 10 4 ([] : List ℚ) ∧ MisereWin 11 4 ([] : List ℚ)) ∧
     (MisereWin 4 4 ([] : List ℤ) ∧ MisereLoss 5 4 ([] : List ℤ) ∧
      MisereLoss 6 4 ([] : List ℤ) ∧ MisereWin 7 4 ([] : List ℤ) ∧
      MisereWin 8 4 ([] : List ℤ)) ∧
     (MisereWin 4 4 ([] : List ℕ) ∧ MisereLoss 5 4 ([] : List ℕ) ∧
      MisereWin 6 4 ([] : List ℕ) ∧ MisereWin 7 4 ([] : List ℕ)) ∧
     (MisereWin 5 5 ([] : List ℚ) ∧ MisereWin 5 5 ([] : List ℕ) ∧ MisereWin 5 5 ([] : List ℤ) ∧
      MisereWin 6 5 ([] : List ℚ))) ∧
    (∀ x : ℤ, x ≠ 0 →
      MisereWin 4 4 ([0, x] : List ℤ) ∧
      ((x ∈ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereLoss 5 4 ([0, x] : List ℤ)) ∧
       (x ∉ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereWin 5 4 ([0, x] : List ℤ))) ∧
      (((x ≤ -6 ∨ 6 ≤ x) → MisereLoss 6 4 ([0, x] : List ℤ)) ∧
       (¬ (x ≤ -6 ∨ 6 ≤ x) → MisereWin 6 4 ([0, x] : List ℤ))) ∧
      MisereWin 7 4 ([0, x] : List ℤ) ∧
      MisereWin 8 4 ([0, x] : List ℤ)) ∧
    ((∀ n : ℕ, 34 ≤ n → MisereWin 5 4 ([] : List (Fin n))) ∧
     (∀ n : ℕ, 55 ≤ n → MisereWin 6 4 ([] : List (Fin n)))) :=
  ⟨prop_grid_misere_d3_complete,
   prop_grid_normal_d3_complete,
   prop_grid_normal_d4_complete,
   prop_grid_normal_d5_complete,
   prop_grid_misere_d4_d5_proved,
   prop_second_moves_Z_4_to_8,
   prop_finite_decks_misere_54_64⟩

end RunGameZ
