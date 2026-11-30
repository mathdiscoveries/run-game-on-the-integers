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

/-!
# Main Refutation Theorems for `RunGameZ`

Combines the verified winning-strategy certificates on `ℚ`, `ℤ`, and `ℕ` with
Lemma S (`normal_iff_misere_nil`) and smallest-card lifting (`nat_misere_lift`)
to refute the printed expectation of Albert, Aldred, Atkinson, Handley, Holton,
McCaughan, and Sagan (*Games of No Chance 3*, 2009, Section 6) that results for
the monotonic sequence game on `ℚ` carry over to `ℤ` and `ℕ`:

- `albert_et_al_2009_refuted`:
  `(MisereWin 5 4 ([] : List ℚ) ∧ ¬ MisereWin 5 4 ([] : List ℤ)) ∧`
  `(NormalWin 6 5 ([] : List ℚ) ∧ ¬ NormalWin 6 5 ([] : List ℤ))`
- `albert_et_al_2009_refuted_full`:
  additionally includes `MisereLoss 5 4 ([] : List ℕ)` and the `P`/`N` forms.
- `misere_5_4_and_6_4_N_contrast`:
  `MisereLoss 5 4 ([] : List ℕ) ∧ MisereWin 6 4 ([] : List ℕ)`.
-/

@[expose] public section

namespace RunGameZ

/-- **Refutation of Albert et al. (2009), Section 6**:
misère `(5, 4)` and normal `(6, 5)` are both First-Player wins on `ℚ`,
whereas neither is a First-Player win on `ℤ` (both are Second-Player wins). -/
theorem albert_et_al_2009_refuted :
    (MisereWin 5 4 ([] : List ℚ) ∧ ¬ MisereWin 5 4 ([] : List ℤ)) ∧
    (NormalWin 6 5 ([] : List ℚ) ∧ ¬ NormalWin 6 5 ([] : List ℤ)) :=
  ⟨⟨misere_5_4_Q_first_wins, not_misere_5_4_Z_first_wins⟩,
   ⟨normal_6_5_Q_first_wins, not_normal_6_5_Z_first_wins⟩⟩

/-- **Full Refutation across `ℚ`, `ℤ`, and `ℕ`**:
misère `(5, 4)` is a First-Player win on `ℚ` and a Second-Player win on both `ℤ` and `ℕ`;
normal `(6, 5)` is a First-Player win on `ℚ` and a Second-Player win on `ℤ`. -/
theorem albert_et_al_2009_refuted_full :
    (MisereWin 5 4 ([] : List ℚ) ∧ MisereLoss 5 4 ([] : List ℤ) ∧ MisereLoss 5 4 ([] : List ℕ)) ∧
    (NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℤ)) :=
  ⟨⟨misere_5_4_Q_first_wins, misere_5_4_Z_second_wins, misere_5_4_N_second_wins⟩,
   ⟨normal_6_5_Q_first_wins, normal_6_5_Z_second_wins⟩⟩

/-- On `ℕ`, misère `(5, 4)` is a Second-Player win (`P`), and consequently
misère `(6, 4)` is a First-Player win (`N`) via opening with `0` (`nat_misere_lift`). -/
theorem misere_5_4_and_6_4_N_contrast :
    MisereLoss 5 4 ([] : List ℕ) ∧ MisereWin 6 4 ([] : List ℕ) :=
  ⟨misere_5_4_N_second_wins, misere_6_4_N_first_wins⟩

end RunGameZ
