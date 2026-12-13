/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Solution

/-!
Hypothesis-satisfiability witnesses (and binder-inhabitation checks) plus
affirmative, negative and mutant definition tests for the `RunGameZ` Challenge
statements.

* Every compared theorem with hypotheses gets a `*_nonvacuous` witness: explicit
  data satisfying every hypothesis at once. Where a hypothesis is a game value
  (`MisereLoss 5 4 []`, `NormalLoss 6 5 []`, `MisereWin 3 3 []`), the witness uses
  the compared certificate theorem that proves it.
* Every definition gets an affirmative test and a negative test on small inputs.
  The game definitions also get constructor-level tests on the `(1, 1)` game,
  which does not depend on any certificate.
-/

@[expose] public section

namespace RunGameZ

/-! ## Definition tests -/

/-- `[0, 1]` contains an increasing run of length 2. -/
theorem hasIncRun_two_int : HasIncRun 2 ([0, 1] : List ℤ) :=
  ⟨[0, 1], List.Sublist.refl _, rfl, by simp⟩

/-- `[1, 0]` contains no increasing run of length 2. -/
theorem not_hasIncRun_two_one_zero : ¬ HasIncRun 2 ([1, 0] : List ℤ) := by
  rintro ⟨sub, hsub, hlen, hpw⟩
  obtain rfl := hsub.eq_of_length (by simp [hlen])
  simp at hpw

/-- `[1, 0]` contains a decreasing run of length 2. -/
theorem hasDecRun_two_int : HasDecRun 2 ([1, 0] : List ℤ) :=
  ⟨[1, 0], List.Sublist.refl _, rfl, by simp⟩

/-- `[0, 1]` contains no decreasing run of length 2. -/
theorem not_hasDecRun_two_zero_one : ¬ HasDecRun 2 ([0, 1] : List ℤ) := by
  rintro ⟨sub, hsub, hlen, hpw⟩
  obtain rfl := hsub.eq_of_length (by simp [hlen])
  simp at hpw

/-- `[0, 1]` is terminal for the `(2, 2)` game through its increasing run. -/
theorem isTerminal_two_two_int : IsTerminal 2 2 ([0, 1] : List ℤ) :=
  Or.inl hasIncRun_two_int

/-- `[0, 1]` is not terminal for the `(3, 3)` game. -/
theorem not_isTerminal_three_three_int : ¬ IsTerminal 3 3 ([0, 1] : List ℤ) := by
  rintro (⟨sub, hsub, hlen, _⟩ | ⟨sub, hsub, hlen, _⟩) <;>
    · have := hsub.length_le
      simp [hlen] at this

/-- Mutant test: the `(3, 3)` position `[0, 1, -1, 1/2]` over `ℚ` is not terminal. -/
theorem not_isTerminal_three_three_rat :
    ¬ IsTerminal 3 3 ([0, 1, -1, (1 / 2 : ℚ)] : List ℚ) :=
  misere_3_3_Q_0_1_neg1_half_safe

/-- `listMax` returns the largest entry. -/
theorem listMax_three_one_two : listMax [3, 1, 2] = 3 := by decide

/-- `listMax` does not return the last entry. -/
theorem listMax_three_one_two_ne : listMax [3, 1, 2] ≠ 2 := by decide

/-- `incEnd [0, 1] 2` is the length of the longest increasing run below `2`. -/
theorem incEnd_zero_one_two : incEnd ([0, 1] : List ℕ) 2 = 2 := by decide

/-- Mutant test: reversing the order drops `incEnd` to `1`. -/
theorem incEnd_one_zero_two_ne : incEnd ([1, 0] : List ℕ) 2 ≠ 2 := by decide

/-- `incEnd` counts only entries below the card. -/
theorem incEnd_zero_one_one : incEnd ([0, 1] : List ℕ) 1 = 1 := by decide

/-- `decEnd [2, 1] 0` is the length of the longest decreasing run above `0`. -/
theorem decEnd_two_one_zero : decEnd ([2, 1] : List ℕ) 0 = 2 := by decide

/-- Mutant test: reversing the order drops `decEnd` to `1`. -/
theorem decEnd_one_two_zero_ne : decEnd ([1, 2] : List ℕ) 0 ≠ 2 := by decide

/-- `cap 3 3 0 0 = C(4, 2) - 1 = 5`. -/
theorem cap_three_three_zero_zero : cap 3 3 0 0 = 5 := by decide

/-- Mutant test: `cap` subtracts one from the binomial coefficient. -/
theorem cap_three_three_zero_zero_ne : cap 3 3 0 0 ≠ 6 := by decide

/-- `cap` vanishes once the increasing side is dead. -/
theorem cap_three_three_two_zero_ne : cap 3 3 2 0 ≠ 1 := by decide

/-- First player loses the misère `(1, 1)` game: every first move ends the game. -/
theorem misereLoss_one_one_int : MisereLoss 1 1 ([] : List ℤ) :=
  MisereLoss.mk fun x _ hnt =>
    absurd (Or.inl ⟨[x], by simp, rfl, List.pairwise_singleton _ _⟩) hnt

/-- First player does not win the misère `(1, 1)` game. -/
theorem not_misereWin_one_one_int : ¬ MisereWin 1 1 ([] : List ℤ) :=
  not_misereWin_of_misereLoss misereLoss_one_one_int

/-- First player wins the normal `(1, 1)` game by making the first run. -/
theorem normalWin_one_one_int : NormalWin 1 1 ([] : List ℤ) :=
  NormalWin.term 0 (by simp) (Or.inl ⟨[0], by simp, rfl, List.pairwise_singleton _ _⟩)

/-- First player does not lose the normal `(1, 1)` game. -/
theorem not_normalLoss_one_one_int : ¬ NormalLoss 1 1 ([] : List ℤ) :=
  fun h => not_normalWin_of_normalLoss h normalWin_one_one_int

/-- First player wins the misère `(3, 3)` game on `ℤ`. -/
theorem misereWin_three_three_int : MisereWin 3 3 ([] : List ℤ) :=
  misere_3_3_Z_first_wins

/-- First player does not win the misère `(5, 4)` game on `ℤ`. -/
theorem not_misereWin_five_four_int : ¬ MisereWin 5 4 ([] : List ℤ) :=
  not_misere_5_4_Z_first_wins

/-- Second player wins the misère `(5, 4)` game on `ℤ`. -/
theorem misereLoss_five_four_int : MisereLoss 5 4 ([] : List ℤ) :=
  misere_5_4_Z_second_wins

/-- Second player does not win the misère `(3, 3)` game on `ℤ`. -/
theorem not_misereLoss_three_three_int : ¬ MisereLoss 3 3 ([] : List ℤ) :=
  fun h => not_misereWin_of_misereLoss h misere_3_3_Z_first_wins

/-- First player wins the normal `(6, 5)` game on `ℚ`. -/
theorem normalWin_six_five_rat : NormalWin 6 5 ([] : List ℚ) :=
  normal_6_5_Q_first_wins

/-- First player does not win the normal `(6, 5)` game on `ℤ`. -/
theorem not_normalWin_six_five_int : ¬ NormalWin 6 5 ([] : List ℤ) :=
  not_normal_6_5_Z_first_wins

/-- Second player wins the normal `(6, 5)` game on `ℤ`. -/
theorem normalLoss_six_five_int : NormalLoss 6 5 ([] : List ℤ) :=
  normal_6_5_Z_second_wins

/-- Second player does not win the normal `(6, 5)` game on `ℚ`. -/
theorem not_normalLoss_six_five_rat : ¬ NormalLoss 6 5 ([] : List ℚ) :=
  fun h => not_normalWin_of_normalLoss h normal_6_5_Q_first_wins

/-! ## Hypothesis-satisfiability witnesses and binder-inhabitation checks -/

theorem hasIncRun_mono_len_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (a₁ a₂ : ℕ) (r : List α) (_ : a₁ ≤ a₂)
      (_ : HasIncRun a₂ r), True :=
  ⟨ℤ, inferInstance, 1, 2, [0, 1], by norm_num, hasIncRun_two_int, trivial⟩

theorem hasDecRun_mono_len_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (d₁ d₂ : ℕ) (r : List α) (_ : d₁ ≤ d₂)
      (_ : HasDecRun d₂ r), True :=
  ⟨ℤ, inferInstance, 1, 2, [1, 0], by norm_num, hasDecRun_two_int, trivial⟩

theorem hasIncRun_sublist_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (a : ℕ) (r₁ r₂ : List α) (_ : r₁.Sublist r₂)
      (_ : HasIncRun a r₁), True :=
  ⟨ℤ, inferInstance, 2, [0, 1], [0, 1, -1], by simp, hasIncRun_two_int, trivial⟩

theorem hasDecRun_sublist_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (d : ℕ) (r₁ r₂ : List α) (_ : r₁.Sublist r₂)
      (_ : HasDecRun d r₁), True :=
  ⟨ℤ, inferInstance, 2, [1, 0], [1, 0, 2], by simp, hasDecRun_two_int, trivial⟩

theorem isTerminal_sublist_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (a d : ℕ) (r₁ r₂ : List α) (_ : r₁.Sublist r₂)
      (_ : IsTerminal a d r₁), True :=
  ⟨ℤ, inferInstance, 2, 2, [0, 1], [0, 1, -1], by simp, isTerminal_two_two_int, trivial⟩

theorem le_listMax_nonvacuous :
    ∃ (xs : List ℕ) (x : ℕ) (_ : x ∈ xs), True :=
  ⟨[3, 1, 2], 1, by simp, trivial⟩

theorem listMax_le_nonvacuous :
    ∃ (xs : List ℕ) (m : ℕ) (_ : ∀ x ∈ xs, x ≤ m), True :=
  ⟨[3, 1, 2], 3, by decide, trivial⟩

theorem exists_mem_listMax_nonvacuous :
    ∃ (xs : List ℕ) (_ : xs ≠ []), True :=
  ⟨[3, 1, 2], by simp, trivial⟩

theorem le_incEnd_of_witness_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (r sub : List α) (v : α) (_ : sub.Sublist r)
      (_ : List.Pairwise (fun x1 x2 : α => x1 < x2) sub) (_ : ∀ x ∈ sub, x < v), True :=
  ⟨ℤ, inferInstance, [0, 1], [0, 1], 2, List.Sublist.refl _, by simp, by simp, trivial⟩

theorem le_decEnd_of_witness_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (r sub : List α) (v : α) (_ : sub.Sublist r)
      (_ : List.Pairwise (fun x1 x2 : α => x1 > x2) sub) (_ : ∀ x ∈ sub, v < x), True :=
  ⟨ℤ, inferInstance, [1, 0], [1, 0], -1, List.Sublist.refl _, by simp, by simp, trivial⟩

theorem exists_incEnd_witness_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : List α) (_ : α), True :=
  ⟨ℤ, inferInstance, [0, 1], 2, trivial⟩

theorem exists_decEnd_witness_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : List α) (_ : α), True :=
  ⟨ℤ, inferInstance, [1, 0], -1, trivial⟩

theorem incEnd_mono_card_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : List α) (u v : α) (_ : u ≤ v), True :=
  ⟨ℤ, inferInstance, [0, 1], 0, 2, by norm_num, trivial⟩

theorem decEnd_anti_card_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : List α) (u v : α) (_ : u ≤ v), True :=
  ⟨ℤ, inferInstance, [1, 0], -1, 0, by norm_num, trivial⟩

theorem sublist_append_singleton_cases_nonvacuous :
    ∃ (α : Type) (r sub : List α) (w : α) (_ : sub.Sublist (r ++ [w])), True :=
  ⟨ℤ, [0], [0, 1], 1, by simp, trivial⟩

theorem incEnd_append_singleton_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : List α) (_ _ : α), True :=
  ⟨ℤ, inferInstance, [0], 1, 2, trivial⟩

theorem decEnd_append_singleton_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : List α) (_ _ : α), True :=
  ⟨ℤ, inferInstance, [1], 0, -1, trivial⟩

theorem hasIncRun_append_singleton_iff_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : ℕ) (_ : List α) (_ : α), True :=
  ⟨ℤ, inferInstance, 2, [0], 1, trivial⟩

theorem hasDecRun_append_singleton_iff_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : ℕ) (_ : List α) (_ : α), True :=
  ⟨ℤ, inferInstance, 2, [1], 0, trivial⟩

theorem isTerminal_append_singleton_iff_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (a d : ℕ) (r : List α) (_ : ¬ IsTerminal a d r) (_ : α),
      True :=
  ⟨ℤ, inferInstance, 3, 3, [0, 1], not_isTerminal_three_three_int, -1, trivial⟩

theorem erdos_szekeres_run_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (a d : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d) (r : List α)
      (_ : r.Nodup) (_ : (a - 1) * (d - 1) < r.length), True :=
  ⟨ℤ, inferInstance, 2, 2, by norm_num, by norm_num, [0, 1], by simp, by simp, trivial⟩

theorem misere_not_both_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ _ : ℕ) (_ : List α), True :=
  ⟨ℤ, inferInstance, 5, 4, [], trivial⟩

theorem not_misereWin_of_misereLoss_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (a d : ℕ) (r : List α) (_ : MisereLoss a d r), True :=
  ⟨ℤ, inferInstance, 5, 4, [], misere_5_4_Z_second_wins, trivial⟩

theorem misere_determinacy_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (a d : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d) (r : List α)
      (_ : r.Nodup), True :=
  ⟨ℤ, inferInstance, 5, 4, by norm_num, by norm_num, [0, 1], by simp, trivial⟩

theorem misereLoss_iff_not_misereWin_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (a d : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d) (r : List α)
      (_ : r.Nodup), True :=
  ⟨ℤ, inferInstance, 5, 4, by norm_num, by norm_num, [0, 1], by simp, trivial⟩

theorem normal_not_both_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ _ : ℕ) (_ : List α), True :=
  ⟨ℤ, inferInstance, 6, 5, [], trivial⟩

theorem not_normalWin_of_normalLoss_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (a d : ℕ) (r : List α) (_ : NormalLoss a d r), True :=
  ⟨ℤ, inferInstance, 6, 5, [], normal_6_5_Z_second_wins, trivial⟩

theorem normal_determinacy_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Infinite α) (a d : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d)
      (r : List α) (_ : r.Nodup), True :=
  ⟨ℤ, inferInstance, inferInstance, 6, 5, by norm_num, by norm_num, [0, 1], by simp, trivial⟩

theorem normalLoss_iff_not_normalWin_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Infinite α) (a d : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d)
      (r : List α) (_ : r.Nodup), True :=
  ⟨ℤ, inferInstance, inferInstance, 6, 5, by norm_num, by norm_num, [0, 1], by simp, trivial⟩

theorem exists_gt_all_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Nonempty α) (_ : NoMaxOrder α) (_ : List α), True :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, [0, 1], trivial⟩

theorem exists_lt_all_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Nonempty α) (_ : NoMinOrder α) (_ : List α), True :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, [0, 1], trivial⟩

theorem noMinMax_exists_term_of_pred_term_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Nonempty α) (_ : NoMinOrder α) (_ : NoMaxOrder α)
      (a d : ℕ) (_ : 2 ≤ a) (_ : 2 ≤ d) (s : List α) (_ : IsTerminal (a - 1) (d - 1) s),
      True :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance, 3, 3, by norm_num,
    by norm_num, [0, 1], isTerminal_two_two_int, trivial⟩

theorem not_terminal_of_not_pred_terminal_append_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (a d : ℕ) (_ : 2 ≤ a) (_ : 2 ≤ d) (r : List α)
      (_ : ¬ IsTerminal (a - 1) (d - 1) r) (_ : α), True :=
  ⟨ℤ, inferInstance, 4, 4, by norm_num, by norm_num, [0, 1],
    not_isTerminal_three_three_int, -1, trivial⟩

theorem normal_iff_misere_of_noMinMax_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Nonempty α) (_ : NoMinOrder α) (_ : NoMaxOrder α)
      (a d : ℕ) (_ : 2 ≤ a) (_ : 2 ≤ d) (r : List α) (_ : r.Nodup)
      (_ : ¬ IsTerminal (a - 1) (d - 1) r), True :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance, 4, 4, by norm_num,
    by norm_num, [0, 1], by simp, not_isTerminal_three_three_int, trivial⟩

theorem normal_iff_misere_nil_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Nonempty α) (_ : NoMinOrder α) (_ : NoMaxOrder α)
      (a d : ℕ) (_ : 2 ≤ a) (_ : 2 ≤ d), True :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance, 6, 5, by norm_num,
    by norm_num, trivial⟩

theorem misere_k_2_even_win_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Nonempty α) (_ : NoMaxOrder α) (k : ℕ) (_ : 2 ≤ k)
      (_ : Even k), True :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, 4, by norm_num, ⟨2, rfl⟩, trivial⟩

theorem misere_k_2_odd_loss_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Nonempty α) (_ : NoMaxOrder α) (k : ℕ) (_ : 1 ≤ k)
      (_ : Odd k), True :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, 3, by norm_num, ⟨1, rfl⟩, trivial⟩

theorem normal_a_3_odd_win_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Nonempty α) (_ : NoMinOrder α) (_ : NoMaxOrder α)
      (a : ℕ) (_ : 3 ≤ a) (_ : Odd a), True :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance, 5, by norm_num, ⟨2, rfl⟩,
    trivial⟩

theorem normal_a_3_even_loss_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Nonempty α) (_ : NoMinOrder α) (_ : NoMaxOrder α)
      (a : ℕ) (_ : 2 ≤ a) (_ : Even a), True :=
  ⟨ℤ, inferInstance, inferInstance, inferInstance, inferInstance, 4, by norm_num, ⟨2, rfl⟩,
    trivial⟩

theorem exists_between_list_lt_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : NoMinOrder α) (_ : DenselyOrdered α) (_ : List α)
      (_ : α), True :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, [0, 2], 1, trivial⟩

theorem exists_between_list_gt_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : NoMaxOrder α) (_ : DenselyOrdered α) (_ : List α)
      (_ : α), True :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, [0, 2], 1, trivial⟩

theorem cap_dead_nonvacuous :
    ∃ (a d f g : ℕ) (_ : ¬ (f + 1 < a ∧ g + 1 < d)), True :=
  ⟨3, 3, 2, 0, by decide, trivial⟩

theorem cap_pos_nonvacuous :
    ∃ (a d f g : ℕ) (_ : f + 1 < a) (_ : g + 1 < d), True :=
  ⟨5, 4, 1, 0, by norm_num, by norm_num, trivial⟩

theorem cap_pos_iff_nonvacuous :
    ∃ (_ _ _ _ : ℕ), True :=
  ⟨5, 4, 1, 0, trivial⟩

theorem cap_recurrence_nonvacuous :
    ∃ (a d f g : ℕ) (_ : f + 1 < a) (_ : g + 1 < d), True :=
  ⟨5, 4, 1, 0, by norm_num, by norm_num, trivial⟩

theorem cap_anti_left_nonvacuous :
    ∃ (_ _ _ _ : ℕ), True :=
  ⟨5, 4, 1, 0, trivial⟩

theorem cap_anti_right_nonvacuous :
    ∃ (_ _ _ _ : ℕ), True :=
  ⟨5, 4, 1, 0, trivial⟩

theorem cap_anti_nonvacuous :
    ∃ (_ _ : ℕ) (f₁ g₁ f₂ g₂ : ℕ) (_ : f₁ ≤ f₂) (_ : g₁ ≤ g₂), True :=
  ⟨5, 4, 0, 0, 1, 2, by norm_num, by norm_num, trivial⟩

theorem hasIncRun_zero_cons_shift_nonvacuous :
    ∃ (_ : ℕ) (_ : List ℕ), True :=
  ⟨2, [0, 1], trivial⟩

theorem hasDecRun_zero_cons_shift_nonvacuous :
    ∃ (d : ℕ) (_ : 2 ≤ d) (_ : List ℕ), True :=
  ⟨2, le_rfl, [1, 0], trivial⟩

theorem isTerminal_zero_cons_shift_nonvacuous :
    ∃ (_ d : ℕ) (_ : 2 ≤ d) (_ : List ℕ), True :=
  ⟨2, 2, le_rfl, [0, 1], trivial⟩

theorem misere_shift_zero_cons_nonvacuous :
    ∃ (_ d : ℕ) (_ : 2 ≤ d), True :=
  ⟨5, 4, by norm_num, trivial⟩

theorem nat_misere_lift_nonvacuous :
    ∃ (a d : ℕ) (_ : 1 ≤ a) (_ : 2 ≤ d) (_ : MisereLoss a d ([] : List ℕ)), True :=
  ⟨5, 4, by norm_num, by norm_num, misere_5_4_N_second_wins, trivial⟩

theorem misere_3_3_Z_0_1_neg1_all_term_nonvacuous :
    ∃ (x : ℤ) (_ : x ∉ ([0, 1, -1] : List ℤ)), True :=
  ⟨2, by decide, trivial⟩

theorem normal_shift_zero_cons_nonvacuous :
    ∃ (_ d : ℕ) (_ : 2 ≤ d), True :=
  ⟨6, 5, by norm_num, trivial⟩

theorem nat_normal_lift_nonvacuous :
    ∃ (a d : ℕ) (_ : 1 ≤ a) (_ : 2 ≤ d) (_ : NormalLoss a d ([] : List ℕ)), True :=
  ⟨6, 5, by norm_num, by norm_num, normal_6_5_N_second_wins, trivial⟩

theorem hasIncRun_map_add_nonvacuous :
    ∃ (_ : ℕ) (_ : ℤ) (_ : List ℤ), True :=
  ⟨2, 3, [0, 1], trivial⟩

theorem hasDecRun_map_add_nonvacuous :
    ∃ (_ : ℕ) (_ : ℤ) (_ : List ℤ), True :=
  ⟨2, 3, [1, 0], trivial⟩

theorem isTerminal_map_add_nonvacuous :
    ∃ (_ _ : ℕ) (_ : ℤ) (_ : List ℤ), True :=
  ⟨2, 2, 3, [0, 1], trivial⟩

theorem misere_translate_int_nonvacuous :
    ∃ (_ _ : ℕ) (_ : ℤ), True :=
  ⟨5, 4, 3, trivial⟩

theorem misereWin_nil_iff_misereLoss_singleton_zero_nonvacuous :
    ∃ (a d : ℕ) (_ : 2 ≤ a) (_ : 2 ≤ d), True :=
  ⟨5, 4, by norm_num, by norm_num, trivial⟩

theorem misere_no_winning_reply_of_win_nonvacuous :
    ∃ (a d : ℕ) (_ : 3 ≤ a) (_ : 3 ≤ d) (_ : MisereWin a d ([] : List ℤ)) (x : ℤ)
      (_ : x ≠ 0), True :=
  ⟨3, 3, le_rfl, le_rfl, misere_3_3_Z_first_wins, 1, one_ne_zero, trivial⟩

theorem misere_8_4_Z_no_winning_reply_nonvacuous :
    ∃ (x : ℤ) (_ : x ≠ 0), True :=
  ⟨1, one_ne_zero, trivial⟩

theorem misere_4_4_Z_no_winning_reply_nonvacuous :
    ∃ (x : ℤ) (_ : x ≠ 0), True :=
  ⟨-1, by norm_num, trivial⟩

theorem misere_5_4_Z_winning_replies_nonvacuous :
    ∃ (x : ℤ) (_ : x ≠ 0), True :=
  ⟨1, one_ne_zero, trivial⟩

theorem misere_7_4_Z_no_winning_reply_nonvacuous :
    ∃ (x : ℤ) (_ : x ≠ 0), True :=
  ⟨5, by norm_num, trivial⟩

theorem misere_6_4_Z_winning_replies_nonvacuous :
    ∃ (x : ℤ) (_ : x ≠ 0), True :=
  ⟨6, by norm_num, trivial⟩

theorem misere_5_4_fin_ge_34_nonvacuous :
    ∃ (n : ℕ) (_ : 34 ≤ n), True :=
  ⟨34, le_rfl, trivial⟩

theorem misere_6_4_fin_ge_55_nonvacuous :
    ∃ (n : ℕ) (_ : 55 ≤ n), True :=
  ⟨55, le_rfl, trivial⟩

theorem prop_second_moves_Z_4_to_8_nonvacuous :
    ∃ (x : ℤ) (_ : x ≠ 0), True :=
  ⟨1, one_ne_zero, trivial⟩

/-! ## Base-1 (`cap1`) and Sharp Finite-Deck (`capSF`) definition tests & witnesses -/

/-- `cap1 6 5 0 0 = 2 * C(9, 5) - 1 = 251`. -/
theorem cap1_six_five_zero_zero_test : cap1 6 5 0 0 = 251 := by decide

/-- Mutant test: `cap1` subtracts one from `2 * C(9, 5)`. -/
theorem cap1_six_five_zero_zero_ne : cap1 6 5 0 0 ≠ 252 := by decide

/-- `cap1` takes value `1` on dead labels (unlike `cap`, which takes `0`). -/
theorem cap1_dead_is_one : cap1 6 5 5 0 = 1 := by decide

/-- Mutant test: `cap1` does not vanish on dead labels. -/
theorem cap1_dead_ne_zero : cap1 6 5 0 4 ≠ 0 := by decide

/-- `capSF 6 5 0 0 = C(9, 5) - C(7, 4) - 1 = 90`. -/
theorem capSF_six_five_zero_zero_test : capSF 6 5 0 0 = 90 := by decide

/-- Mutant test: `capSF 6 5 0 0` is strictly below `cap 6 5 0 0 = 125`. -/
theorem capSF_six_five_zero_zero_ne : capSF 6 5 0 0 ≠ 125 := by decide

/-- `capSF` vanishes at the suicidal corner `(a - 2, d - 2) = (4, 3)`. -/
theorem capSF_six_five_corner_zero : capSF 6 5 4 3 = 0 := by decide

/-- `capSF` equals `1` on adjacent boundary labels `(4, 2)` and `(3, 3)`. -/
theorem capSF_six_five_edges_one : capSF 6 5 4 2 = 1 ∧ capSF 6 5 3 3 = 1 := by decide

theorem cap1_dead_nonvacuous :
    ∃ (a d f g : ℕ) (_ : ¬ (f + 1 < a ∧ g + 1 < d)), True :=
  ⟨6, 5, 5, 0, by decide, trivial⟩

theorem cap1_eq_two_mul_cap_add_one_nonvacuous :
    ∃ (_ _ _ _ : ℕ), True :=
  ⟨6, 5, 0, 0, trivial⟩

theorem cap1_pos_nonvacuous :
    ∃ (_ _ _ _ : ℕ), True :=
  ⟨6, 5, 0, 0, trivial⟩

theorem cap1_recurrence_nonvacuous :
    ∃ (a d f g : ℕ) (_ : f + 1 < a) (_ : g + 1 < d), True :=
  ⟨6, 5, 0, 0, by decide, by decide, trivial⟩

theorem cap1_anti_left_nonvacuous :
    ∃ (_ _ _ _ : ℕ), True :=
  ⟨6, 5, 0, 0, trivial⟩

theorem cap1_anti_right_nonvacuous :
    ∃ (_ _ _ _ : ℕ), True :=
  ⟨6, 5, 0, 0, trivial⟩

theorem cap1_anti_nonvacuous :
    ∃ (_ _ : ℕ) (f₁ g₁ f₂ g₂ : ℕ) (_ : f₁ ≤ f₂) (_ : g₁ ≤ g₂), True :=
  ⟨6, 5, 0, 0, 1, 1, by decide, by decide, trivial⟩

theorem cap1_ge_erdos_szekeres_nonvacuous :
    ∃ (a d : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d), True :=
  ⟨6, 5, by decide, by decide, trivial⟩

theorem normal_fintype_determinacy_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Fintype α) (a d : ℕ)
      (_ : 1 ≤ a) (_ : 1 ≤ d) (_ : (a - 1) * (d - 1) + 1 ≤ Fintype.card α)
      (r : List α) (_ : r.Nodup) (_ : ¬ IsTerminal a d r), True :=
  ⟨Fin 5, inferInstance, inferInstance, 3, 3, by decide, by decide, by decide,
   [], List.nodup_nil, not_isTerminal_nil (by decide) (by decide), trivial⟩

theorem normal_fin_determinacy_nonvacuous :
    ∃ (a d n : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d) (_ : (a - 1) * (d - 1) + 1 ≤ n)
      (r : List (Fin n)) (_ : r.Nodup) (_ : ¬ IsTerminal a d r), True :=
  ⟨3, 3, 5, by decide, by decide, by decide,
   [], List.nodup_nil, not_isTerminal_nil (by decide) (by decide), trivial⟩

theorem normal_fin_nil_determinacy_nonvacuous :
    ∃ (a d n : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d) (_ : (a - 1) * (d - 1) + 1 ≤ n), True :=
  ⟨6, 5, 21, by decide, by decide, by decide, trivial⟩

theorem normalLoss_fin_iff_not_normalWin_nonvacuous :
    ∃ (a d n : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d) (_ : (a - 1) * (d - 1) + 1 ≤ n)
      (r : List (Fin n)) (_ : r.Nodup) (_ : ¬ IsTerminal a d r), True :=
  ⟨3, 3, 5, by decide, by decide, by decide,
   [], List.nodup_nil, not_isTerminal_nil (by decide) (by decide), trivial⟩

theorem normal_fin_ge_cap1_equiv_nonvacuous :
    ∃ (a d n m : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d)
      (_ : cap1 a d 0 0 ≤ n) (_ : cap1 a d 0 0 ≤ m), True :=
  ⟨6, 5, 251, 300, by decide, by decide, by decide, by decide, trivial⟩

theorem normal_fin_ge_cap1_iff_nonvacuous :
    ∃ (a d n : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ d) (_ : cap1 a d 0 0 ≤ n), True :=
  ⟨6, 5, 251, by decide, by decide, by decide, trivial⟩

theorem normal_6_5_fin_ge_251_iff_nonvacuous :
    ∃ (n : ℕ) (_ : 251 ≤ n), True :=
  ⟨251, le_rfl, trivial⟩

theorem capSF_dead_nonvacuous :
    ∃ (a d f g : ℕ) (_ : ¬ (f + 1 < a ∧ g + 1 < d)), True :=
  ⟨6, 5, 5, 0, by decide, trivial⟩

theorem capSF_corner_nonvacuous :
    ∃ (a d f g : ℕ) (_ : f + 2 = a) (_ : g + 2 = d), True :=
  ⟨6, 5, 4, 3, by decide, by decide, trivial⟩

theorem capSF_pos_iff_nonvacuous :
    ∃ (_ _ _ _ : ℕ), True :=
  ⟨6, 5, 0, 0, trivial⟩

theorem capSF_recurrence_nonvacuous :
    ∃ (a d f g : ℕ) (_ : 1 ≤ capSF a d f g), True :=
  ⟨6, 5, 0, 0, by decide, trivial⟩

theorem capSF_anti_nonvacuous :
    ∃ (_ _ : ℕ) (f₁ g₁ f₂ g₂ : ℕ) (_ : f₁ ≤ f₂) (_ : g₁ ≤ g₂), True :=
  ⟨6, 5, 0, 0, 1, 1, by decide, by decide, trivial⟩

theorem normal_6_5_fin_ge_90_nonvacuous :
    ∃ (n : ℕ) (_ : 90 ≤ n), True :=
  ⟨90, le_rfl, trivial⟩

theorem normal_6_5_fin_ge_251_nonvacuous :
    ∃ (n : ℕ) (_ : 251 ≤ n), True :=
  ⟨251, le_rfl, trivial⟩

/-! ## Three-valued finite-deck definitions and hypothesis witnesses -/

/-- On `Fin 0`, the empty position is a 3-valued misère draw (no unused cards remain). -/
theorem misere3Draw_one_one_fin_zero : Misere3Draw 1 1 ([] : List (Fin 0)) :=
  ⟨fun ⟨v, _, _, _⟩ => Fin.elim0 v, fun ⟨⟨v, _⟩, _⟩ => Fin.elim0 v⟩

/-- `misere (3, 3)` on `Fin 4` is not a 3-valued draw (First Player wins). -/
theorem not_misere3Draw_three_three_fin_4 : ¬ Misere3Draw 3 3 ([] : List (Fin 4)) :=
  fun h => h.1 fin3_misere_3_3_le_20.2.2.2.1

/-- On `Fin 1`, `misere (1, 1)` is a 3-valued loss: an unused card exists, and it completes a run. -/
theorem misere3Loss_one_one_fin_1 : Misere3Loss 1 1 ([] : List (Fin 1)) :=
  Misere3Loss.mk ⟨(0 : Fin 1), by simp⟩ fun v _ hnt =>
    absurd (Or.inl ⟨[v], by simp, rfl, List.pairwise_singleton _ _⟩) hnt

/-- On `Fin 0`, `misere (1, 1)` is not a 3-valued loss (deck exhaustion is a draw, not a loss). -/
theorem not_misere3Loss_one_one_fin_0 : ¬ Misere3Loss 1 1 ([] : List (Fin 0)) :=
  fun ⟨⟨v, _⟩, _⟩ => Fin.elim0 v

/-- On `Fin 2`, First Player wins 3-valued `misere (2, 2)` by playing `0`, forcing `1` to complete `(0, 1)`. -/
theorem misere3Win_two_two_fin_2 : Misere3Win 2 2 ([] : List (Fin 2)) :=
  Misere3Win.mk (0 : Fin 2) (by simp)
    (by
      rintro (⟨sub, hsub, hlen, _⟩ | ⟨sub, hsub, hlen, _⟩) <;>
        · have := hsub.length_le; simp [hlen] at this)
    (Misere3Loss.mk ⟨(1 : Fin 2), by decide⟩ fun v hv hnt => by
      rcases v with ⟨k, hk⟩
      match k with
      | 0 =>
        exact False.elim (hv (by change (⟨0, hk⟩ : Fin 2) ∈ [(0 : Fin 2)]; exact List.mem_singleton.mpr (Fin.ext rfl)))
      | 1 =>
        have h1 : (⟨1, hk⟩ : Fin 2) = (1 : Fin 2) := Fin.ext rfl
        rw [h1] at hnt
        exact False.elim (hnt (Or.inl ⟨[(0 : Fin 2), (1 : Fin 2)], List.Sublist.refl _, rfl, by decide⟩))
      | _ + 2 => omega)

/-- On `Fin 1`, First Player does not win 3-valued `misere (1, 1)`. -/
theorem not_misere3Win_one_one_fin_1 : ¬ Misere3Win 1 1 ([] : List (Fin 1)) :=
  fun ⟨v, _, hnt, _⟩ => hnt (Or.inl ⟨[v], by simp, rfl, List.pairwise_singleton _ _⟩)

theorem misere3_iff_misere_of_card_ge_nonvacuous :
    ∃ (α : Type) (_ : LinearOrder α) (_ : Fintype α) (a d : ℕ)
      (_ : 1 ≤ a) (_ : 1 ≤ d) (_ : (a - 1) * (d - 1) + 1 ≤ Fintype.card α)
      (r : List α) (_ : r.Nodup) (_ : ¬ IsTerminal a d r), True :=
  ⟨Fin 5, inferInstance, inferInstance, 3, 3, by decide, by decide, by decide,
   [], List.nodup_nil, not_isTerminal_nil (by decide) (by decide), trivial⟩

theorem misere_6_5_Z_no_winning_reply_nonvacuous :
    ∃ (x : ℤ) (_ : x ≠ 0), True :=
  ⟨1, by decide, trivial⟩

theorem misere_9_4_Z_winning_replies_nonvacuous :
    ∃ (x : ℤ) (_ : x ≠ 0), True :=
  ⟨1, by decide, trivial⟩

theorem prop_second_moves_Z_4_to_9_nonvacuous :
    ∃ (x : ℤ) (_ : x ≠ 0), True :=
  ⟨1, by decide, trivial⟩

end RunGameZ
