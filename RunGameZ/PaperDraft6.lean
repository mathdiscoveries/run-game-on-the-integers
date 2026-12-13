/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.PaperDraft2
public import RunGameZ.CertMisere84N
public import RunGameZ.CertMisere65Z
public import RunGameZ.CertMisere65N
public import RunGameZ.CertMisere94Z
public import RunGameZ.CertMisere94N
public import RunGameZ.CertSecondMoves94
public import RunGameZ.CertFin3Table20

/-!
# Extended Outcome-Grid, Second-Move, and 3-Valued Finite-Deck Bundle (`RunGameZ`)

Additive pure-kernel facade extending `PaperDraft2.lean` without altering any
previously compared declaration:

- `prop_grid_misere_d4_d5_99_of_101`: extends the `misere (a, 4)` / `misere (a, 5)` block
  from 21 to 27 pure-kernel cells (`misere_8_4_N`, `misere_6_5_Z`, `misere_6_5_N`,
  `misere_9_4_Z`, `misere_9_4_N`, and `misere_10_4_N` via `nat_misere_lift`), bringing the
  extended infinite-deck outcome grid to **99 of 101 cells** and **8 Lean-proved
  disagreements with `ℚ`** (8 of 9 in the reported computational grid) in pure-kernel
  Lean 4 (`0 sorry` outside `Challenge.lean`, `0 native_decide`, standard 3 axioms).
- `prop_second_moves_Z_4_to_9`: extends the exact all-`ℤ` second-move winning-reply
  classification for misère `(a, 4)` after opening `0` to `a = 4, 5, 6, 7, 8, 9` (for ALL `x : ℤ, x ≠ 0`).
- `prop_grid_finite_draft6_core`: master Proposition 5 pure-kernel bundle combining all
  99/101 infinite-deck cells, all-`ℤ` misère `(a, 4)` second-move replies after opening `0` (`a = 4..9`), the large finite-deck
  theorems (`n ≥ 34, 55, 90, 251`), and the complete 320-entry `n ≤ 20` 3-valued finite-deck
  table (`prop_fin3_misere_table_le_20`).
-/

@[expose] public section

namespace RunGameZ

/-- **Extended `misere (a, 4)` and `misere (a, 5)` Pure-Kernel Grid Block (27 cells; 99/101 total)**:
All 8 `misere (4..11, 4)` on `ℚ`, `misere (4..9, 4)` on `ℤ` (6 cells), `misere (4..10, 4)` on `ℕ`
(7 cells), all 3 `misere (5, 5)`, and all 3 `misere (6, 5)` cells. Only `misere (10, 4)` on `ℤ`
and `misere (11, 4)` on `ℤ` remain outside pure-kernel Lean. -/
theorem prop_grid_misere_d4_d5_99_of_101 :
    (MisereWin 4 4 ([] : List ℚ) ∧ MisereWin 5 4 ([] : List ℚ) ∧ MisereWin 6 4 ([] : List ℚ) ∧
     MisereWin 7 4 ([] : List ℚ) ∧ MisereWin 8 4 ([] : List ℚ) ∧ MisereWin 9 4 ([] : List ℚ) ∧
     MisereWin 10 4 ([] : List ℚ) ∧ MisereWin 11 4 ([] : List ℚ)) ∧
    (MisereWin 4 4 ([] : List ℤ) ∧ MisereLoss 5 4 ([] : List ℤ) ∧
     MisereLoss 6 4 ([] : List ℤ) ∧ MisereWin 7 4 ([] : List ℤ) ∧
     MisereWin 8 4 ([] : List ℤ) ∧ MisereLoss 9 4 ([] : List ℤ)) ∧
    (MisereWin 4 4 ([] : List ℕ) ∧ MisereLoss 5 4 ([] : List ℕ) ∧
     MisereWin 6 4 ([] : List ℕ) ∧ MisereWin 7 4 ([] : List ℕ) ∧
     MisereWin 8 4 ([] : List ℕ) ∧ MisereLoss 9 4 ([] : List ℕ) ∧
     MisereWin 10 4 ([] : List ℕ)) ∧
    (MisereWin 5 5 ([] : List ℚ) ∧ MisereWin 5 5 ([] : List ℕ) ∧ MisereWin 5 5 ([] : List ℤ) ∧
     MisereWin 6 5 ([] : List ℚ) ∧ MisereWin 6 5 ([] : List ℕ) ∧ MisereWin 6 5 ([] : List ℤ)) :=
  ⟨⟨misere_4_4_Q_first_wins, misere_5_4_Q_first_wins, misere_6_4_Q_first_wins,
    misere_7_4_Q_first_wins, misere_8_4_Q_first_wins, misere_9_4_Q_first_wins,
    misere_10_4_Q_first_wins, misere_11_4_Q_first_wins⟩,
   ⟨misere_4_4_Z_first_wins, misere_5_4_Z_second_wins,
    misere_6_4_Z_second_wins, misere_7_4_Z_first_wins,
    misere_8_4_Z_first_wins, misere_9_4_Z_second_wins⟩,
   ⟨misere_4_4_N_first_wins, misere_5_4_N_second_wins,
    misere_6_4_N_first_wins, misere_7_4_N_first_wins,
    misere_8_4_N_first_wins, misere_9_4_N_second_wins,
    misere_10_4_N_first_wins⟩,
   ⟨misere_5_5_Q_first_wins, misere_5_5_N_first_wins, misere_5_5_Z_first_wins,
    misere_6_5_Q_first_wins, misere_6_5_N_first_wins, misere_6_5_Z_first_wins⟩⟩

/-- **Exact Second-Move Winning Replies to `0` on `ℤ` in Misère `(a, 4)` (`a = 4, 5, 6, 7, 8, 9`, for ALL `x ≠ 0`)**:
- `a = 4, 7, 8`: no reply `x ≠ 0` wins;
- `a = 5`: winning replies are the exact near cards `{-4, -3, -2, -1, 1, 2, 3}`;
- `a = 6`: winning replies flip completely to the far cards `x ≤ -6 ∨ 6 ≤ x`;
- `a = 9`: winning replies return to the exact finite near band `{-6, -5, -4, -3, -2, -1, 1, 2, 3}`. -/
theorem prop_second_moves_Z_4_to_9 (x : ℤ) (hx : x ≠ 0) :
    MisereWin 4 4 ([0, x] : List ℤ) ∧
    ((x ∈ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereLoss 5 4 ([0, x] : List ℤ)) ∧
     (x ∉ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereWin 5 4 ([0, x] : List ℤ))) ∧
    (((x ≤ -6 ∨ 6 ≤ x) → MisereLoss 6 4 ([0, x] : List ℤ)) ∧
     (¬ (x ≤ -6 ∨ 6 ≤ x) → MisereWin 6 4 ([0, x] : List ℤ))) ∧
    MisereWin 7 4 ([0, x] : List ℤ) ∧
    MisereWin 8 4 ([0, x] : List ℤ) ∧
    ((x ∈ ([-6, -5, -4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereLoss 9 4 ([0, x] : List ℤ)) ∧
     (x ∉ ([-6, -5, -4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereWin 9 4 ([0, x] : List ℤ))) :=
  ⟨misere_4_4_Z_no_winning_reply x hx,
   misere_5_4_Z_winning_replies x hx,
   misere_6_4_Z_winning_replies x hx,
   misere_7_4_Z_no_winning_reply x hx,
   misere_8_4_Z_no_winning_reply x hx,
   misere_9_4_Z_winning_replies x hx⟩

/-- **Extended Proposition 5 Pure-Kernel Bundle (`prop_grid_finite_draft6_core`)**:
Bundles:
- 99 of 101 infinite-deck extended outcome-grid cells (34/34 on `ℚ`, 8 Lean-proved
  disagreements with `ℚ`, 8 of 9 in the reported computational grid; leaving only
  `misere (10, 4)` and `misere (11, 4)` on `ℤ`),
- complete all-`ℤ` second-move winning-reply classification for misère `(a, 4)` after opening `0` for `a = 4..9`,
- large finite-deck theorems `Fin n` for `misere (5, 4)` (`n ≥ 34`), `misere (6, 4)` (`n ≥ 55`),
  and `normal (6, 5)` (`n ≥ 90`, hence `n ≥ 251`),
- complete 320-entry 3-valued misère finite-deck table for all 16 pairs and `1 ≤ n ≤ 20`. -/
theorem prop_grid_finite_draft6_core :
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
      MisereWin 8 4 ([] : List ℤ) ∧ MisereLoss 9 4 ([] : List ℤ)) ∧
     (MisereWin 4 4 ([] : List ℕ) ∧ MisereLoss 5 4 ([] : List ℕ) ∧
      MisereWin 6 4 ([] : List ℕ) ∧ MisereWin 7 4 ([] : List ℕ) ∧
      MisereWin 8 4 ([] : List ℕ) ∧ MisereLoss 9 4 ([] : List ℕ) ∧
      MisereWin 10 4 ([] : List ℕ)) ∧
     (MisereWin 5 5 ([] : List ℚ) ∧ MisereWin 5 5 ([] : List ℕ) ∧ MisereWin 5 5 ([] : List ℤ) ∧
      MisereWin 6 5 ([] : List ℚ) ∧ MisereWin 6 5 ([] : List ℕ) ∧ MisereWin 6 5 ([] : List ℤ))) ∧
    (∀ x : ℤ, x ≠ 0 →
      MisereWin 4 4 ([0, x] : List ℤ) ∧
      ((x ∈ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereLoss 5 4 ([0, x] : List ℤ)) ∧
       (x ∉ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereWin 5 4 ([0, x] : List ℤ))) ∧
      (((x ≤ -6 ∨ 6 ≤ x) → MisereLoss 6 4 ([0, x] : List ℤ)) ∧
       (¬ (x ≤ -6 ∨ 6 ≤ x) → MisereWin 6 4 ([0, x] : List ℤ))) ∧
      MisereWin 7 4 ([0, x] : List ℤ) ∧
      MisereWin 8 4 ([0, x] : List ℤ) ∧
      ((x ∈ ([-6, -5, -4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereLoss 9 4 ([0, x] : List ℤ)) ∧
       (x ∉ ([-6, -5, -4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereWin 9 4 ([0, x] : List ℤ)))) ∧
    ((∀ n : ℕ, 34 ≤ n → MisereWin 5 4 ([] : List (Fin n))) ∧
     (∀ n : ℕ, 55 ≤ n → MisereWin 6 4 ([] : List (Fin n))) ∧
     (∀ n : ℕ, 90 ≤ n → NormalWin 6 5 ([] : List (Fin n))) ∧
     (∀ n : ℕ, 251 ≤ n → NormalWin 6 5 ([] : List (Fin n)))) ∧
    ((Misere3Draw 3 3 ([] : List (Fin 1)) ∧ Misere3Draw 3 3 ([] : List (Fin 2)) ∧ Misere3Draw 3 3 ([] : List (Fin 3)) ∧ Misere3Win 3 3 ([] : List (Fin 4)) ∧ Misere3Win 3 3 ([] : List (Fin 5)) ∧ Misere3Win 3 3 ([] : List (Fin 6)) ∧ Misere3Win 3 3 ([] : List (Fin 7)) ∧ Misere3Win 3 3 ([] : List (Fin 8)) ∧ Misere3Win 3 3 ([] : List (Fin 9)) ∧ Misere3Win 3 3 ([] : List (Fin 10)) ∧ Misere3Win 3 3 ([] : List (Fin 11)) ∧ Misere3Win 3 3 ([] : List (Fin 12)) ∧ Misere3Win 3 3 ([] : List (Fin 13)) ∧ Misere3Win 3 3 ([] : List (Fin 14)) ∧ Misere3Win 3 3 ([] : List (Fin 15)) ∧ Misere3Win 3 3 ([] : List (Fin 16)) ∧ Misere3Win 3 3 ([] : List (Fin 17)) ∧ Misere3Win 3 3 ([] : List (Fin 18)) ∧ Misere3Win 3 3 ([] : List (Fin 19)) ∧ Misere3Win 3 3 ([] : List (Fin 20))) ∧
     (Misere3Draw 4 3 ([] : List (Fin 1)) ∧ Misere3Draw 4 3 ([] : List (Fin 2)) ∧ Misere3Draw 4 3 ([] : List (Fin 3)) ∧ Misere3Draw 4 3 ([] : List (Fin 4)) ∧ Misere3Loss 4 3 ([] : List (Fin 5)) ∧ Misere3Win 4 3 ([] : List (Fin 6)) ∧ Misere3Win 4 3 ([] : List (Fin 7)) ∧ Misere3Win 4 3 ([] : List (Fin 8)) ∧ Misere3Win 4 3 ([] : List (Fin 9)) ∧ Misere3Win 4 3 ([] : List (Fin 10)) ∧ Misere3Win 4 3 ([] : List (Fin 11)) ∧ Misere3Win 4 3 ([] : List (Fin 12)) ∧ Misere3Win 4 3 ([] : List (Fin 13)) ∧ Misere3Win 4 3 ([] : List (Fin 14)) ∧ Misere3Win 4 3 ([] : List (Fin 15)) ∧ Misere3Win 4 3 ([] : List (Fin 16)) ∧ Misere3Win 4 3 ([] : List (Fin 17)) ∧ Misere3Win 4 3 ([] : List (Fin 18)) ∧ Misere3Win 4 3 ([] : List (Fin 19)) ∧ Misere3Win 4 3 ([] : List (Fin 20))) ∧
     (Misere3Draw 5 3 ([] : List (Fin 1)) ∧ Misere3Draw 5 3 ([] : List (Fin 2)) ∧ Misere3Draw 5 3 ([] : List (Fin 3)) ∧ Misere3Draw 5 3 ([] : List (Fin 4)) ∧ Misere3Draw 5 3 ([] : List (Fin 5)) ∧ Misere3Win 5 3 ([] : List (Fin 6)) ∧ Misere3Loss 5 3 ([] : List (Fin 7)) ∧ Misere3Loss 5 3 ([] : List (Fin 8)) ∧ Misere3Loss 5 3 ([] : List (Fin 9)) ∧ Misere3Win 5 3 ([] : List (Fin 10)) ∧ Misere3Win 5 3 ([] : List (Fin 11)) ∧ Misere3Win 5 3 ([] : List (Fin 12)) ∧ Misere3Win 5 3 ([] : List (Fin 13)) ∧ Misere3Win 5 3 ([] : List (Fin 14)) ∧ Misere3Win 5 3 ([] : List (Fin 15)) ∧ Misere3Win 5 3 ([] : List (Fin 16)) ∧ Misere3Win 5 3 ([] : List (Fin 17)) ∧ Misere3Win 5 3 ([] : List (Fin 18)) ∧ Misere3Win 5 3 ([] : List (Fin 19)) ∧ Misere3Win 5 3 ([] : List (Fin 20))) ∧
     (Misere3Draw 6 3 ([] : List (Fin 1)) ∧ Misere3Draw 6 3 ([] : List (Fin 2)) ∧ Misere3Draw 6 3 ([] : List (Fin 3)) ∧ Misere3Draw 6 3 ([] : List (Fin 4)) ∧ Misere3Draw 6 3 ([] : List (Fin 5)) ∧ Misere3Draw 6 3 ([] : List (Fin 6)) ∧ Misere3Draw 6 3 ([] : List (Fin 7)) ∧ Misere3Win 6 3 ([] : List (Fin 8)) ∧ Misere3Win 6 3 ([] : List (Fin 9)) ∧ Misere3Win 6 3 ([] : List (Fin 10)) ∧ Misere3Win 6 3 ([] : List (Fin 11)) ∧ Misere3Win 6 3 ([] : List (Fin 12)) ∧ Misere3Win 6 3 ([] : List (Fin 13)) ∧ Misere3Win 6 3 ([] : List (Fin 14)) ∧ Misere3Win 6 3 ([] : List (Fin 15)) ∧ Misere3Win 6 3 ([] : List (Fin 16)) ∧ Misere3Win 6 3 ([] : List (Fin 17)) ∧ Misere3Win 6 3 ([] : List (Fin 18)) ∧ Misere3Win 6 3 ([] : List (Fin 19)) ∧ Misere3Win 6 3 ([] : List (Fin 20))) ∧
     (Misere3Draw 7 3 ([] : List (Fin 1)) ∧ Misere3Draw 7 3 ([] : List (Fin 2)) ∧ Misere3Draw 7 3 ([] : List (Fin 3)) ∧ Misere3Draw 7 3 ([] : List (Fin 4)) ∧ Misere3Draw 7 3 ([] : List (Fin 5)) ∧ Misere3Draw 7 3 ([] : List (Fin 6)) ∧ Misere3Draw 7 3 ([] : List (Fin 7)) ∧ Misere3Draw 7 3 ([] : List (Fin 8)) ∧ Misere3Loss 7 3 ([] : List (Fin 9)) ∧ Misere3Win 7 3 ([] : List (Fin 10)) ∧ Misere3Win 7 3 ([] : List (Fin 11)) ∧ Misere3Win 7 3 ([] : List (Fin 12)) ∧ Misere3Win 7 3 ([] : List (Fin 13)) ∧ Misere3Win 7 3 ([] : List (Fin 14)) ∧ Misere3Win 7 3 ([] : List (Fin 15)) ∧ Misere3Win 7 3 ([] : List (Fin 16)) ∧ Misere3Win 7 3 ([] : List (Fin 17)) ∧ Misere3Win 7 3 ([] : List (Fin 18)) ∧ Misere3Win 7 3 ([] : List (Fin 19)) ∧ Misere3Win 7 3 ([] : List (Fin 20))) ∧
     (Misere3Draw 8 3 ([] : List (Fin 1)) ∧ Misere3Draw 8 3 ([] : List (Fin 2)) ∧ Misere3Draw 8 3 ([] : List (Fin 3)) ∧ Misere3Draw 8 3 ([] : List (Fin 4)) ∧ Misere3Draw 8 3 ([] : List (Fin 5)) ∧ Misere3Draw 8 3 ([] : List (Fin 6)) ∧ Misere3Draw 8 3 ([] : List (Fin 7)) ∧ Misere3Draw 8 3 ([] : List (Fin 8)) ∧ Misere3Draw 8 3 ([] : List (Fin 9)) ∧ Misere3Win 8 3 ([] : List (Fin 10)) ∧ Misere3Loss 8 3 ([] : List (Fin 11)) ∧ Misere3Loss 8 3 ([] : List (Fin 12)) ∧ Misere3Win 8 3 ([] : List (Fin 13)) ∧ Misere3Win 8 3 ([] : List (Fin 14)) ∧ Misere3Win 8 3 ([] : List (Fin 15)) ∧ Misere3Win 8 3 ([] : List (Fin 16)) ∧ Misere3Win 8 3 ([] : List (Fin 17)) ∧ Misere3Win 8 3 ([] : List (Fin 18)) ∧ Misere3Win 8 3 ([] : List (Fin 19)) ∧ Misere3Win 8 3 ([] : List (Fin 20))) ∧
     (Misere3Draw 9 3 ([] : List (Fin 1)) ∧ Misere3Draw 9 3 ([] : List (Fin 2)) ∧ Misere3Draw 9 3 ([] : List (Fin 3)) ∧ Misere3Draw 9 3 ([] : List (Fin 4)) ∧ Misere3Draw 9 3 ([] : List (Fin 5)) ∧ Misere3Draw 9 3 ([] : List (Fin 6)) ∧ Misere3Draw 9 3 ([] : List (Fin 7)) ∧ Misere3Draw 9 3 ([] : List (Fin 8)) ∧ Misere3Draw 9 3 ([] : List (Fin 9)) ∧ Misere3Draw 9 3 ([] : List (Fin 10)) ∧ Misere3Draw 9 3 ([] : List (Fin 11)) ∧ Misere3Win 9 3 ([] : List (Fin 12)) ∧ Misere3Win 9 3 ([] : List (Fin 13)) ∧ Misere3Win 9 3 ([] : List (Fin 14)) ∧ Misere3Win 9 3 ([] : List (Fin 15)) ∧ Misere3Win 9 3 ([] : List (Fin 16)) ∧ Misere3Win 9 3 ([] : List (Fin 17)) ∧ Misere3Win 9 3 ([] : List (Fin 18)) ∧ Misere3Win 9 3 ([] : List (Fin 19)) ∧ Misere3Win 9 3 ([] : List (Fin 20))) ∧
     (Misere3Draw 4 4 ([] : List (Fin 1)) ∧ Misere3Draw 4 4 ([] : List (Fin 2)) ∧ Misere3Draw 4 4 ([] : List (Fin 3)) ∧ Misere3Draw 4 4 ([] : List (Fin 4)) ∧ Misere3Draw 4 4 ([] : List (Fin 5)) ∧ Misere3Win 4 4 ([] : List (Fin 6)) ∧ Misere3Loss 4 4 ([] : List (Fin 7)) ∧ Misere3Win 4 4 ([] : List (Fin 8)) ∧ Misere3Win 4 4 ([] : List (Fin 9)) ∧ Misere3Win 4 4 ([] : List (Fin 10)) ∧ Misere3Win 4 4 ([] : List (Fin 11)) ∧ Misere3Win 4 4 ([] : List (Fin 12)) ∧ Misere3Win 4 4 ([] : List (Fin 13)) ∧ Misere3Win 4 4 ([] : List (Fin 14)) ∧ Misere3Win 4 4 ([] : List (Fin 15)) ∧ Misere3Win 4 4 ([] : List (Fin 16)) ∧ Misere3Win 4 4 ([] : List (Fin 17)) ∧ Misere3Win 4 4 ([] : List (Fin 18)) ∧ Misere3Win 4 4 ([] : List (Fin 19)) ∧ Misere3Win 4 4 ([] : List (Fin 20))) ∧
     (Misere3Draw 5 4 ([] : List (Fin 1)) ∧ Misere3Draw 5 4 ([] : List (Fin 2)) ∧ Misere3Draw 5 4 ([] : List (Fin 3)) ∧ Misere3Draw 5 4 ([] : List (Fin 4)) ∧ Misere3Draw 5 4 ([] : List (Fin 5)) ∧ Misere3Draw 5 4 ([] : List (Fin 6)) ∧ Misere3Draw 5 4 ([] : List (Fin 7)) ∧ Misere3Win 5 4 ([] : List (Fin 8)) ∧ Misere3Win 5 4 ([] : List (Fin 9)) ∧ Misere3Win 5 4 ([] : List (Fin 10)) ∧ Misere3Loss 5 4 ([] : List (Fin 11)) ∧ Misere3Win 5 4 ([] : List (Fin 12)) ∧ Misere3Win 5 4 ([] : List (Fin 13)) ∧ Misere3Win 5 4 ([] : List (Fin 14)) ∧ Misere3Win 5 4 ([] : List (Fin 15)) ∧ Misere3Win 5 4 ([] : List (Fin 16)) ∧ Misere3Win 5 4 ([] : List (Fin 17)) ∧ Misere3Win 5 4 ([] : List (Fin 18)) ∧ Misere3Win 5 4 ([] : List (Fin 19)) ∧ Misere3Win 5 4 ([] : List (Fin 20))) ∧
     (Misere3Draw 6 4 ([] : List (Fin 1)) ∧ Misere3Draw 6 4 ([] : List (Fin 2)) ∧ Misere3Draw 6 4 ([] : List (Fin 3)) ∧ Misere3Draw 6 4 ([] : List (Fin 4)) ∧ Misere3Draw 6 4 ([] : List (Fin 5)) ∧ Misere3Draw 6 4 ([] : List (Fin 6)) ∧ Misere3Draw 6 4 ([] : List (Fin 7)) ∧ Misere3Draw 6 4 ([] : List (Fin 8)) ∧ Misere3Draw 6 4 ([] : List (Fin 9)) ∧ Misere3Win 6 4 ([] : List (Fin 10)) ∧ Misere3Loss 6 4 ([] : List (Fin 11)) ∧ Misere3Win 6 4 ([] : List (Fin 12)) ∧ Misere3Loss 6 4 ([] : List (Fin 13)) ∧ Misere3Loss 6 4 ([] : List (Fin 14)) ∧ Misere3Win 6 4 ([] : List (Fin 15)) ∧ Misere3Win 6 4 ([] : List (Fin 16)) ∧ Misere3Win 6 4 ([] : List (Fin 17)) ∧ Misere3Win 6 4 ([] : List (Fin 18)) ∧ Misere3Win 6 4 ([] : List (Fin 19)) ∧ Misere3Win 6 4 ([] : List (Fin 20))) ∧
     (Misere3Draw 7 4 ([] : List (Fin 1)) ∧ Misere3Draw 7 4 ([] : List (Fin 2)) ∧ Misere3Draw 7 4 ([] : List (Fin 3)) ∧ Misere3Draw 7 4 ([] : List (Fin 4)) ∧ Misere3Draw 7 4 ([] : List (Fin 5)) ∧ Misere3Draw 7 4 ([] : List (Fin 6)) ∧ Misere3Draw 7 4 ([] : List (Fin 7)) ∧ Misere3Draw 7 4 ([] : List (Fin 8)) ∧ Misere3Draw 7 4 ([] : List (Fin 9)) ∧ Misere3Win 7 4 ([] : List (Fin 10)) ∧ Misere3Loss 7 4 ([] : List (Fin 11)) ∧ Misere3Win 7 4 ([] : List (Fin 12)) ∧ Misere3Win 7 4 ([] : List (Fin 13)) ∧ Misere3Win 7 4 ([] : List (Fin 14)) ∧ Misere3Win 7 4 ([] : List (Fin 15)) ∧ Misere3Win 7 4 ([] : List (Fin 16)) ∧ Misere3Win 7 4 ([] : List (Fin 17)) ∧ Misere3Win 7 4 ([] : List (Fin 18)) ∧ Misere3Win 7 4 ([] : List (Fin 19)) ∧ Misere3Win 7 4 ([] : List (Fin 20))) ∧
     (Misere3Draw 8 4 ([] : List (Fin 1)) ∧ Misere3Draw 8 4 ([] : List (Fin 2)) ∧ Misere3Draw 8 4 ([] : List (Fin 3)) ∧ Misere3Draw 8 4 ([] : List (Fin 4)) ∧ Misere3Draw 8 4 ([] : List (Fin 5)) ∧ Misere3Draw 8 4 ([] : List (Fin 6)) ∧ Misere3Draw 8 4 ([] : List (Fin 7)) ∧ Misere3Draw 8 4 ([] : List (Fin 8)) ∧ Misere3Draw 8 4 ([] : List (Fin 9)) ∧ Misere3Draw 8 4 ([] : List (Fin 10)) ∧ Misere3Draw 8 4 ([] : List (Fin 11)) ∧ Misere3Win 8 4 ([] : List (Fin 12)) ∧ Misere3Win 8 4 ([] : List (Fin 13)) ∧ Misere3Win 8 4 ([] : List (Fin 14)) ∧ Misere3Draw 8 4 ([] : List (Fin 15)) ∧ Misere3Win 8 4 ([] : List (Fin 16)) ∧ Misere3Win 8 4 ([] : List (Fin 17)) ∧ Misere3Win 8 4 ([] : List (Fin 18)) ∧ Misere3Win 8 4 ([] : List (Fin 19)) ∧ Misere3Loss 8 4 ([] : List (Fin 20))) ∧
     (Misere3Draw 9 4 ([] : List (Fin 1)) ∧ Misere3Draw 9 4 ([] : List (Fin 2)) ∧ Misere3Draw 9 4 ([] : List (Fin 3)) ∧ Misere3Draw 9 4 ([] : List (Fin 4)) ∧ Misere3Draw 9 4 ([] : List (Fin 5)) ∧ Misere3Draw 9 4 ([] : List (Fin 6)) ∧ Misere3Draw 9 4 ([] : List (Fin 7)) ∧ Misere3Draw 9 4 ([] : List (Fin 8)) ∧ Misere3Draw 9 4 ([] : List (Fin 9)) ∧ Misere3Draw 9 4 ([] : List (Fin 10)) ∧ Misere3Draw 9 4 ([] : List (Fin 11)) ∧ Misere3Draw 9 4 ([] : List (Fin 12)) ∧ Misere3Draw 9 4 ([] : List (Fin 13)) ∧ Misere3Win 9 4 ([] : List (Fin 14)) ∧ Misere3Loss 9 4 ([] : List (Fin 15)) ∧ Misere3Win 9 4 ([] : List (Fin 16)) ∧ Misere3Loss 9 4 ([] : List (Fin 17)) ∧ Misere3Win 9 4 ([] : List (Fin 18)) ∧ Misere3Win 9 4 ([] : List (Fin 19)) ∧ Misere3Draw 9 4 ([] : List (Fin 20))) ∧
     (Misere3Draw 5 5 ([] : List (Fin 1)) ∧ Misere3Draw 5 5 ([] : List (Fin 2)) ∧ Misere3Draw 5 5 ([] : List (Fin 3)) ∧ Misere3Draw 5 5 ([] : List (Fin 4)) ∧ Misere3Draw 5 5 ([] : List (Fin 5)) ∧ Misere3Draw 5 5 ([] : List (Fin 6)) ∧ Misere3Draw 5 5 ([] : List (Fin 7)) ∧ Misere3Draw 5 5 ([] : List (Fin 8)) ∧ Misere3Draw 5 5 ([] : List (Fin 9)) ∧ Misere3Draw 5 5 ([] : List (Fin 10)) ∧ Misere3Draw 5 5 ([] : List (Fin 11)) ∧ Misere3Win 5 5 ([] : List (Fin 12)) ∧ Misere3Loss 5 5 ([] : List (Fin 13)) ∧ Misere3Win 5 5 ([] : List (Fin 14)) ∧ Misere3Loss 5 5 ([] : List (Fin 15)) ∧ Misere3Win 5 5 ([] : List (Fin 16)) ∧ Misere3Win 5 5 ([] : List (Fin 17)) ∧ Misere3Win 5 5 ([] : List (Fin 18)) ∧ Misere3Win 5 5 ([] : List (Fin 19)) ∧ Misere3Win 5 5 ([] : List (Fin 20))) ∧
     (Misere3Draw 6 5 ([] : List (Fin 1)) ∧ Misere3Draw 6 5 ([] : List (Fin 2)) ∧ Misere3Draw 6 5 ([] : List (Fin 3)) ∧ Misere3Draw 6 5 ([] : List (Fin 4)) ∧ Misere3Draw 6 5 ([] : List (Fin 5)) ∧ Misere3Draw 6 5 ([] : List (Fin 6)) ∧ Misere3Draw 6 5 ([] : List (Fin 7)) ∧ Misere3Draw 6 5 ([] : List (Fin 8)) ∧ Misere3Draw 6 5 ([] : List (Fin 9)) ∧ Misere3Draw 6 5 ([] : List (Fin 10)) ∧ Misere3Draw 6 5 ([] : List (Fin 11)) ∧ Misere3Win 6 5 ([] : List (Fin 12)) ∧ Misere3Loss 6 5 ([] : List (Fin 13)) ∧ Misere3Win 6 5 ([] : List (Fin 14)) ∧ Misere3Win 6 5 ([] : List (Fin 15)) ∧ Misere3Win 6 5 ([] : List (Fin 16)) ∧ Misere3Loss 6 5 ([] : List (Fin 17)) ∧ Misere3Win 6 5 ([] : List (Fin 18)) ∧ Misere3Win 6 5 ([] : List (Fin 19)) ∧ Misere3Win 6 5 ([] : List (Fin 20))) ∧
     (Misere3Draw 7 5 ([] : List (Fin 1)) ∧ Misere3Draw 7 5 ([] : List (Fin 2)) ∧ Misere3Draw 7 5 ([] : List (Fin 3)) ∧ Misere3Draw 7 5 ([] : List (Fin 4)) ∧ Misere3Draw 7 5 ([] : List (Fin 5)) ∧ Misere3Draw 7 5 ([] : List (Fin 6)) ∧ Misere3Draw 7 5 ([] : List (Fin 7)) ∧ Misere3Draw 7 5 ([] : List (Fin 8)) ∧ Misere3Draw 7 5 ([] : List (Fin 9)) ∧ Misere3Draw 7 5 ([] : List (Fin 10)) ∧ Misere3Draw 7 5 ([] : List (Fin 11)) ∧ Misere3Win 7 5 ([] : List (Fin 12)) ∧ Misere3Draw 7 5 ([] : List (Fin 13)) ∧ Misere3Win 7 5 ([] : List (Fin 14)) ∧ Misere3Loss 7 5 ([] : List (Fin 15)) ∧ Misere3Win 7 5 ([] : List (Fin 16)) ∧ Misere3Loss 7 5 ([] : List (Fin 17)) ∧ Misere3Win 7 5 ([] : List (Fin 18)) ∧ Misere3Win 7 5 ([] : List (Fin 19)) ∧ Misere3Loss 7 5 ([] : List (Fin 20)))) :=
  ⟨prop_grid_misere_d3_complete,
   prop_grid_normal_d3_complete,
   prop_grid_normal_d4_complete,
   prop_grid_normal_d5_complete,
   prop_grid_misere_d4_d5_99_of_101,
   prop_second_moves_Z_4_to_9,
   prop_finite_decks_complete,
   prop_fin3_misere_table_le_20⟩

end RunGameZ
