/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

namespace RunGameZ

section GeneralOrder

variable {α : Type*} [LinearOrder α]

def HasIncRun (a : ℕ) (r : List α) : Prop :=
  ∃ sub : List α, sub.Sublist r ∧ sub.length = a ∧ sub.Pairwise (· < ·)

def HasDecRun (d : ℕ) (r : List α) : Prop :=
  ∃ sub : List α, sub.Sublist r ∧ sub.length = d ∧ sub.Pairwise (· > ·)

def IsTerminal (a d : ℕ) (r : List α) : Prop :=
  HasIncRun a r ∨ HasDecRun d r

def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

def incEnd (r : List α) (v : α) : ℕ :=
  listMax ((r.sublists.filter fun s => decide (s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < v)).map List.length)

def decEnd (r : List α) (v : α) : ℕ :=
  listMax ((r.sublists.filter fun s => decide (s.Pairwise (· > ·) ∧ ∀ x ∈ s, v < x)).map List.length)

mutual
  inductive MisereWin (a d : ℕ) : List α → Prop where
    | mk {r : List α} (x : α) (hx : x ∉ r) (hnt : ¬ IsTerminal a d (r ++ [x]))
        (hloss : MisereLoss a d (r ++ [x])) : MisereWin a d r

  inductive MisereLoss (a d : ℕ) : List α → Prop where
    | mk {r : List α}
        (h : ∀ x : α, x ∉ r → ¬ IsTerminal a d (r ++ [x]) → MisereWin a d (r ++ [x])) :
        MisereLoss a d r
end

mutual
  inductive NormalWin (a d : ℕ) : List α → Prop where
    | term {r : List α} (x : α) (hx : x ∉ r) (ht : IsTerminal a d (r ++ [x])) :
        NormalWin a d r
    | step {r : List α} (x : α) (hx : x ∉ r) (hnt : ¬ IsTerminal a d (r ++ [x]))
        (hloss : NormalLoss a d (r ++ [x])) : NormalWin a d r

  inductive NormalLoss (a d : ℕ) : List α → Prop where
    | mk {r : List α} (hne : ∃ x : α, x ∉ r)
        (hnt : ∀ x : α, x ∉ r → ¬ IsTerminal a d (r ++ [x]))
        (hwin : ∀ x : α, x ∉ r → NormalWin a d (r ++ [x])) :
        NormalLoss a d r
end

theorem hasIncRun_mono_len {a₁ a₂ : ℕ} {r : List α} (h : a₁ ≤ a₂) (hrun : HasIncRun a₂ r) :
    HasIncRun a₁ r := by sorry
theorem hasDecRun_mono_len {d₁ d₂ : ℕ} {r : List α} (h : d₁ ≤ d₂) (hrun : HasDecRun d₂ r) :
    HasDecRun d₁ r := by sorry
theorem hasIncRun_sublist {a : ℕ} {r₁ r₂ : List α} (h : r₁.Sublist r₂) (hrun : HasIncRun a r₁) :
    HasIncRun a r₂ := by sorry
theorem hasDecRun_sublist {d : ℕ} {r₁ r₂ : List α} (h : r₁.Sublist r₂) (hrun : HasDecRun d r₁) :
    HasDecRun d r₂ := by sorry
theorem isTerminal_sublist {a d : ℕ} {r₁ r₂ : List α} (h : r₁.Sublist r₂)
    (ht : IsTerminal a d r₁) : IsTerminal a d r₂ := by sorry
theorem le_listMax {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : x ≤ listMax xs := by sorry
theorem listMax_le {xs : List ℕ} {m : ℕ} (h : ∀ x ∈ xs, x ≤ m) : listMax xs ≤ m := by sorry
theorem exists_mem_listMax {xs : List ℕ} (hne : xs ≠ []) : listMax xs ∈ xs := by sorry
theorem le_incEnd_of_witness {r sub : List α} {v : α}
    (hsub : sub.Sublist r) (hpw : sub.Pairwise (· < ·)) (hlt : ∀ x ∈ sub, x < v) :
    sub.length ≤ incEnd r v := by sorry
theorem le_decEnd_of_witness {r sub : List α} {v : α}
    (hsub : sub.Sublist r) (hpw : sub.Pairwise (· > ·)) (hgt : ∀ x ∈ sub, v < x) :
    sub.length ≤ decEnd r v := by sorry
theorem exists_incEnd_witness (r : List α) (v : α) :
    ∃ sub : List α, sub.Sublist r ∧ sub.length = incEnd r v ∧
      sub.Pairwise (· < ·) ∧ ∀ x ∈ sub, x < v := by sorry
theorem exists_decEnd_witness (r : List α) (v : α) :
    ∃ sub : List α, sub.Sublist r ∧ sub.length = decEnd r v ∧
      sub.Pairwise (· > ·) ∧ ∀ x ∈ sub, v < x := by sorry
theorem incEnd_mono_card {r : List α} {u v : α} (h : u ≤ v) : incEnd r u ≤ incEnd r v := by sorry
theorem decEnd_anti_card {r : List α} {u v : α} (h : u ≤ v) : decEnd r v ≤ decEnd r u := by sorry
omit [LinearOrder α] in
theorem sublist_append_singleton_cases {r sub : List α} {w : α} (h : sub.Sublist (r ++ [w])) :
    sub.Sublist r ∨ ∃ sub', sub'.Sublist r ∧ sub = sub' ++ [w] := by sorry
theorem incEnd_append_singleton (r : List α) (w v : α) :
    incEnd (r ++ [w]) v = if w < v then max (incEnd r v) (incEnd r w + 1) else incEnd r v := by sorry
theorem decEnd_append_singleton (r : List α) (w v : α) :
    decEnd (r ++ [w]) v = if v < w then max (decEnd r v) (decEnd r w + 1) else decEnd r v := by sorry
theorem hasIncRun_append_singleton_iff (a : ℕ) (r : List α) (v : α) :
    HasIncRun a (r ++ [v]) ↔ HasIncRun a r ∨ a ≤ incEnd r v + 1 := by sorry
theorem hasDecRun_append_singleton_iff (d : ℕ) (r : List α) (v : α) :
    HasDecRun d (r ++ [v]) ↔ HasDecRun d r ∨ d ≤ decEnd r v + 1 := by sorry
theorem isTerminal_append_singleton_iff {a d : ℕ} {r : List α} (hnt : ¬ IsTerminal a d r) (v : α) :
    IsTerminal a d (r ++ [v]) ↔ a ≤ incEnd r v + 1 ∨ d ≤ decEnd r v + 1 := by sorry
theorem erdos_szekeres_run {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {r : List α}
    (hnodup : r.Nodup) (hlen : (a - 1) * (d - 1) < r.length) :
    IsTerminal a d r := by sorry
theorem misere_not_both {a d : ℕ} {r : List α} :
    ¬ (MisereWin a d r ∧ MisereLoss a d r) := by sorry
theorem not_misereWin_of_misereLoss {a d : ℕ} {r : List α} (hl : MisereLoss a d r) :
    ¬ MisereWin a d r := by sorry
theorem misere_determinacy {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {r : List α}
    (hnodup : r.Nodup) : MisereWin a d r ∨ MisereLoss a d r := by sorry
theorem misereLoss_iff_not_misereWin {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {r : List α}
    (hnodup : r.Nodup) : MisereLoss a d r ↔ ¬ MisereWin a d r := by sorry
theorem normal_not_both {a d : ℕ} {r : List α} :
    ¬ (NormalWin a d r ∧ NormalLoss a d r) := by sorry
theorem not_normalWin_of_normalLoss {a d : ℕ} {r : List α} (hl : NormalLoss a d r) :
    ¬ NormalWin a d r := by sorry
theorem normal_determinacy [Infinite α] {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {r : List α}
    (hnodup : r.Nodup) : NormalWin a d r ∨ NormalLoss a d r := by sorry
theorem normalLoss_iff_not_normalWin [Infinite α] {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    {r : List α} (hnodup : r.Nodup) : NormalLoss a d r ↔ ¬ NormalWin a d r := by sorry
theorem exists_gt_all [Nonempty α] [NoMaxOrder α] (s : List α) :
    ∃ y : α, ∀ w ∈ s, w < y := by sorry
theorem exists_lt_all [Nonempty α] [NoMinOrder α] (s : List α) :
    ∃ y : α, ∀ w ∈ s, y < w := by sorry
theorem noMinMax_exists_term_of_pred_term [Nonempty α] [NoMinOrder α] [NoMaxOrder α]
    {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) {s : List α} (ht : IsTerminal (a - 1) (d - 1) s) :
    ∃ y : α, y ∉ s ∧ IsTerminal a d (s ++ [y]) := by sorry
theorem not_terminal_of_not_pred_terminal_append {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d)
    {r : List α} (hnt : ¬ IsTerminal (a - 1) (d - 1) r) (x : α) :
    ¬ IsTerminal a d (r ++ [x]) := by sorry
theorem normal_iff_misere_of_noMinMax [Nonempty α] [NoMinOrder α] [NoMaxOrder α]
    {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) {r : List α}
    (hnodup : r.Nodup) (hnt : ¬ IsTerminal (a - 1) (d - 1) r) :
    (NormalWin a d r ↔ MisereWin (a - 1) (d - 1) r) ∧
    (NormalLoss a d r ↔ MisereLoss (a - 1) (d - 1) r) := by sorry
theorem normal_iff_misere_nil [Nonempty α] [NoMinOrder α] [NoMaxOrder α]
    {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) :
    (NormalWin a d ([] : List α) ↔ MisereWin (a - 1) (d - 1) ([] : List α)) ∧
    (NormalLoss a d ([] : List α) ↔ MisereLoss (a - 1) (d - 1) ([] : List α)) := by sorry
theorem misere_k_2_even_win [Nonempty α] [NoMaxOrder α] {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    MisereWin k 2 ([] : List α) := by sorry
theorem misere_k_2_odd_loss [Nonempty α] [NoMaxOrder α] {k : ℕ} (hk : 1 ≤ k) (ho : Odd k) :
    MisereLoss k 2 ([] : List α) := by sorry
theorem normal_a_3_odd_win [Nonempty α] [NoMinOrder α] [NoMaxOrder α]
    {a : ℕ} (ha : 3 ≤ a) (ho : Odd a) :
    NormalWin a 3 ([] : List α) := by sorry
theorem normal_a_3_even_loss [Nonempty α] [NoMinOrder α] [NoMaxOrder α]
    {a : ℕ} (ha : 2 ≤ a) (he : Even a) :
    NormalLoss a 3 ([] : List α) := by sorry

end GeneralOrder

section DenseOrder
variable {α : Type*} [LinearOrder α] [Nonempty α] [NoMinOrder α] [NoMaxOrder α] [DenselyOrdered α]

omit [Nonempty α] [NoMaxOrder α] in
theorem exists_between_list_lt (r : List α) (v : α) :
    ∃ u : α, u < v ∧ ∀ w ∈ r, w < v → w < u := by sorry
omit [Nonempty α] [NoMinOrder α] in
theorem exists_between_list_gt (r : List α) (v : α) :
    ∃ u : α, v < u ∧ ∀ w ∈ r, v < w → u < w := by sorry

end DenseOrder

def cap (a d f g : ℕ) : ℕ :=
  if f + 1 < a ∧ g + 1 < d then
    Nat.choose ((a - f - 1) + (d - g - 1)) (a - f - 1) - 1
  else 0

theorem cap_dead {a d f g : ℕ} (h : ¬ (f + 1 < a ∧ g + 1 < d)) : cap a d f g = 0 := by sorry
theorem cap_pos {a d f g : ℕ} (hf : f + 1 < a) (hg : g + 1 < d) :
    1 ≤ cap a d f g := by sorry
theorem cap_pos_iff {a d f g : ℕ} : 1 ≤ cap a d f g ↔ f + 1 < a ∧ g + 1 < d := by sorry
theorem cap_recurrence {a d f g : ℕ} (hf : f + 1 < a) (hg : g + 1 < d) :
    cap a d f g = cap a d (f + 1) g + cap a d f (g + 1) + 1 := by sorry
theorem cap_anti_left {a d f g : ℕ} : cap a d (f + 1) g ≤ cap a d f g := by sorry
theorem cap_anti_right {a d f g : ℕ} : cap a d f (g + 1) ≤ cap a d f g := by sorry
theorem cap_anti {a d f₁ g₁ f₂ g₂ : ℕ} (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    cap a d f₂ g₂ ≤ cap a d f₁ g₁ := by sorry
theorem hasIncRun_zero_cons_shift {a : ℕ} (s : List ℕ) :
    HasIncRun (a + 1) (0 :: s.map (· + 1)) ↔ HasIncRun a s := by sorry
theorem hasDecRun_zero_cons_shift {d : ℕ} (hd : 2 ≤ d) (s : List ℕ) :
    HasDecRun d (0 :: s.map (· + 1)) ↔ HasDecRun d s := by sorry
theorem isTerminal_zero_cons_shift {a d : ℕ} (hd : 2 ≤ d) (s : List ℕ) :
    IsTerminal (a + 1) d (0 :: s.map (· + 1)) ↔ IsTerminal a d s := by sorry
theorem misere_shift_zero_cons {a d : ℕ} (hd : 2 ≤ d) :
    (∀ s : List ℕ, MisereWin a d s → MisereWin (a + 1) d (0 :: s.map (· + 1))) ∧
    (∀ s : List ℕ, MisereLoss a d s → MisereLoss (a + 1) d (0 :: s.map (· + 1))) := by sorry
theorem nat_misere_lift {a d : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d)
    (hloss : MisereLoss a d ([] : List ℕ)) :
    MisereWin (a + 1) d ([] : List ℕ) := by sorry
theorem misere_3_3_Z_0_1_neg1_all_term (x : ℤ) (hx : x ∉ ([0, 1, -1] : List ℤ)) :
    IsTerminal 3 3 ([0, 1, -1] ++ [x]) := by sorry
theorem misere_3_3_Q_0_1_neg1_half_safe :
    ¬ IsTerminal 3 3 ([0, 1, -1, (1 / 2 : ℚ)] : List ℚ) := by sorry
theorem misere_3_3_Z_first_wins : MisereWin 3 3 ([] : List ℤ) := by sorry
theorem normal_shift_zero_cons {a d : ℕ} (hd : 2 ≤ d) :
    (∀ s : List ℕ, NormalWin a d s → NormalWin (a + 1) d (0 :: s.map (· + 1))) ∧
    (∀ s : List ℕ, NormalLoss a d s → NormalLoss (a + 1) d (0 :: s.map (· + 1))) := by sorry
theorem nat_normal_lift {a d : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d)
    (hloss : NormalLoss a d ([] : List ℕ)) :
    NormalWin (a + 1) d ([] : List ℕ) := by sorry
theorem hasIncRun_map_add (a : ℕ) (c : ℤ) (r : List ℤ) :
    HasIncRun a (r.map (· + c)) ↔ HasIncRun a r := by sorry
theorem hasDecRun_map_add (d : ℕ) (c : ℤ) (r : List ℤ) :
    HasDecRun d (r.map (· + c)) ↔ HasDecRun d r := by sorry
theorem isTerminal_map_add (a d : ℕ) (c : ℤ) (r : List ℤ) :
    IsTerminal a d (r.map (· + c)) ↔ IsTerminal a d r := by sorry
theorem misere_translate_int (a d : ℕ) (c : ℤ) :
    (∀ r : List ℤ, MisereWin a d r → MisereWin a d (r.map (· + c))) ∧
    (∀ r : List ℤ, MisereLoss a d r → MisereLoss a d (r.map (· + c))) := by sorry
theorem misereWin_nil_iff_misereLoss_singleton_zero {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) :
    MisereWin a d ([] : List ℤ) ↔ MisereLoss a d ([0] : List ℤ) := by sorry
theorem misere_no_winning_reply_of_win {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
    (hw : MisereWin a d ([] : List ℤ)) (x : ℤ) (hx : x ≠ 0) :
    MisereWin a d ([0, x] : List ℤ) := by sorry
theorem misere_5_4_Q_first_wins : MisereWin 5 4 ([] : List ℚ) := by sorry
theorem normal_6_5_Q_first_wins : NormalWin 6 5 ([] : List ℚ) := by sorry
theorem misere_5_4_Z_second_wins : MisereLoss 5 4 ([] : List ℤ) := by sorry
theorem not_misere_5_4_Z_first_wins : ¬ MisereWin 5 4 ([] : List ℤ) := by sorry
theorem normal_6_5_Z_second_wins : NormalLoss 6 5 ([] : List ℤ) := by sorry
theorem not_normal_6_5_Z_first_wins : ¬ NormalWin 6 5 ([] : List ℤ) := by sorry
theorem misere_5_4_N_second_wins : MisereLoss 5 4 ([] : List ℕ) := by sorry
theorem not_misere_5_4_N_first_wins : ¬ MisereWin 5 4 ([] : List ℕ) := by sorry
theorem misere_6_4_N_first_wins : MisereWin 6 4 ([] : List ℕ) := by sorry
theorem albert_et_al_2009_refuted :
    (MisereWin 5 4 ([] : List ℚ) ∧ ¬ MisereWin 5 4 ([] : List ℤ)) ∧
    (NormalWin 6 5 ([] : List ℚ) ∧ ¬ NormalWin 6 5 ([] : List ℤ)) := by sorry
theorem albert_et_al_2009_refuted_full :
    (MisereWin 5 4 ([] : List ℚ) ∧ MisereLoss 5 4 ([] : List ℤ) ∧ MisereLoss 5 4 ([] : List ℕ)) ∧
    (NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℤ)) := by sorry
theorem misere_5_4_and_6_4_N_contrast :
    MisereLoss 5 4 ([] : List ℕ) ∧ MisereWin 6 4 ([] : List ℕ) := by sorry
theorem misere_6_4_Q_first_wins : MisereWin 6 4 ([] : List ℚ) := by sorry
theorem normal_7_5_Q_first_wins : NormalWin 7 5 ([] : List ℚ) := by sorry
theorem misere_6_4_Z_second_wins : MisereLoss 6 4 ([] : List ℤ) := by sorry
theorem not_misere_6_4_Z_first_wins : ¬ MisereWin 6 4 ([] : List ℤ) := by sorry
theorem normal_7_5_Z_second_wins : NormalLoss 7 5 ([] : List ℤ) := by sorry
theorem not_normal_7_5_Z_first_wins : ¬ NormalWin 7 5 ([] : List ℤ) := by sorry
theorem thm_misere64_complete :
    MisereWin 6 4 ([] : List ℚ) ∧ MisereWin 6 4 ([] : List ℕ) ∧
    MisereLoss 6 4 ([] : List ℤ) := by sorry
theorem normal_6_5_N_second_wins : NormalLoss 6 5 ([] : List ℕ) := by sorry
theorem not_normal_6_5_N_first_wins : ¬ NormalWin 6 5 ([] : List ℕ) := by sorry
theorem thm_normal65_complete :
    NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℤ) ∧
    NormalLoss 6 5 ([] : List ℕ) := by sorry
theorem normal_7_5_N_first_wins : NormalWin 7 5 ([] : List ℕ) := by sorry
theorem prop_normal75_complete :
    NormalWin 7 5 ([] : List ℚ) ∧ NormalWin 7 5 ([] : List ℕ) ∧
    NormalLoss 7 5 ([] : List ℤ) := by sorry
theorem misere_3_3_Q_first_wins : MisereWin 3 3 ([] : List ℚ) := by sorry
theorem misere_4_3_Q_first_wins : MisereWin 4 3 ([] : List ℚ) := by sorry
theorem misere_5_3_Q_first_wins : MisereWin 5 3 ([] : List ℚ) := by sorry
theorem misere_6_3_Q_first_wins : MisereWin 6 3 ([] : List ℚ) := by sorry
theorem misere_7_3_Q_first_wins : MisereWin 7 3 ([] : List ℚ) := by sorry
theorem misere_8_3_Q_first_wins : MisereWin 8 3 ([] : List ℚ) := by sorry
theorem misere_9_3_Q_first_wins : MisereWin 9 3 ([] : List ℚ) := by sorry
theorem misere_10_3_Q_first_wins : MisereWin 10 3 ([] : List ℚ) := by sorry
theorem misere_4_4_Q_first_wins : MisereWin 4 4 ([] : List ℚ) := by sorry
theorem misere_7_4_Q_first_wins : MisereWin 7 4 ([] : List ℚ) := by sorry
theorem misere_8_4_Q_first_wins : MisereWin 8 4 ([] : List ℚ) := by sorry
theorem misere_9_4_Q_first_wins : MisereWin 9 4 ([] : List ℚ) := by sorry
theorem misere_10_4_Q_first_wins : MisereWin 10 4 ([] : List ℚ) := by sorry
theorem misere_11_4_Q_first_wins : MisereWin 11 4 ([] : List ℚ) := by sorry
theorem misere_5_5_Q_first_wins : MisereWin 5 5 ([] : List ℚ) := by sorry
theorem misere_6_5_Q_first_wins : MisereWin 6 5 ([] : List ℚ) := by sorry
theorem normal_4_4_Q_first_wins : NormalWin 4 4 ([] : List ℚ) := by sorry
theorem normal_5_4_Q_first_wins : NormalWin 5 4 ([] : List ℚ) := by sorry
theorem normal_6_4_Q_first_wins : NormalWin 6 4 ([] : List ℚ) := by sorry
theorem normal_7_4_Q_first_wins : NormalWin 7 4 ([] : List ℚ) := by sorry
theorem normal_8_4_Q_first_wins : NormalWin 8 4 ([] : List ℚ) := by sorry
theorem normal_5_5_Q_first_wins : NormalWin 5 5 ([] : List ℚ) := by sorry
theorem normal_3_3_Q_first_wins : NormalWin 3 3 ([] : List ℚ) := by sorry
theorem normal_3_3_Z_first_wins : NormalWin 3 3 ([] : List ℤ) := by sorry
theorem normal_4_3_Q_second_wins : NormalLoss 4 3 ([] : List ℚ) := by sorry
theorem normal_4_3_Z_second_wins : NormalLoss 4 3 ([] : List ℤ) := by sorry
theorem normal_5_3_Q_first_wins : NormalWin 5 3 ([] : List ℚ) := by sorry
theorem normal_5_3_Z_first_wins : NormalWin 5 3 ([] : List ℤ) := by sorry
theorem normal_6_3_Q_second_wins : NormalLoss 6 3 ([] : List ℚ) := by sorry
theorem normal_6_3_Z_second_wins : NormalLoss 6 3 ([] : List ℤ) := by sorry
theorem normal_7_3_Q_first_wins : NormalWin 7 3 ([] : List ℚ) := by sorry
theorem normal_7_3_Z_first_wins : NormalWin 7 3 ([] : List ℤ) := by sorry
theorem normal_8_3_Q_second_wins : NormalLoss 8 3 ([] : List ℚ) := by sorry
theorem normal_8_3_Z_second_wins : NormalLoss 8 3 ([] : List ℤ) := by sorry
theorem normal_9_3_Q_first_wins : NormalWin 9 3 ([] : List ℚ) := by sorry
theorem normal_9_3_Z_first_wins : NormalWin 9 3 ([] : List ℤ) := by sorry
theorem normal_10_3_Q_second_wins : NormalLoss 10 3 ([] : List ℚ) := by sorry
theorem normal_10_3_Z_second_wins : NormalLoss 10 3 ([] : List ℤ) := by sorry
theorem misere_3_3_N_first_wins : MisereWin 3 3 ([] : List ℕ) := by sorry
theorem misere_4_3_Z_first_wins : MisereWin 4 3 ([] : List ℤ) := by sorry
theorem misere_4_3_N_first_wins : MisereWin 4 3 ([] : List ℕ) := by sorry
theorem misere_5_3_Z_first_wins : MisereWin 5 3 ([] : List ℤ) := by sorry
theorem misere_5_3_N_first_wins : MisereWin 5 3 ([] : List ℕ) := by sorry
theorem misere_6_3_Z_first_wins : MisereWin 6 3 ([] : List ℤ) := by sorry
theorem misere_6_3_N_first_wins : MisereWin 6 3 ([] : List ℕ) := by sorry
theorem misere_7_3_Z_first_wins : MisereWin 7 3 ([] : List ℤ) := by sorry
theorem misere_7_3_N_first_wins : MisereWin 7 3 ([] : List ℕ) := by sorry
theorem misere_8_3_Z_first_wins : MisereWin 8 3 ([] : List ℤ) := by sorry
theorem misere_8_3_N_first_wins : MisereWin 8 3 ([] : List ℕ) := by sorry
theorem misere_9_3_Z_first_wins : MisereWin 9 3 ([] : List ℤ) := by sorry
theorem misere_9_3_N_first_wins : MisereWin 9 3 ([] : List ℕ) := by sorry
theorem misere_10_3_Z_first_wins : MisereWin 10 3 ([] : List ℤ) := by sorry
theorem misere_10_3_N_first_wins : MisereWin 10 3 ([] : List ℕ) := by sorry
theorem normal_4_4_Z_first_wins : NormalWin 4 4 ([] : List ℤ) := by sorry
theorem normal_5_4_Z_first_wins : NormalWin 5 4 ([] : List ℤ) := by sorry
theorem normal_6_4_Z_first_wins : NormalWin 6 4 ([] : List ℤ) := by sorry
theorem normal_7_4_Z_first_wins : NormalWin 7 4 ([] : List ℤ) := by sorry
theorem normal_8_4_Z_first_wins : NormalWin 8 4 ([] : List ℤ) := by sorry
theorem normal_3_3_N_first_wins : NormalWin 3 3 ([] : List ℕ) := by sorry
theorem normal_4_3_N_second_wins : NormalLoss 4 3 ([] : List ℕ) := by sorry
theorem normal_6_3_N_second_wins : NormalLoss 6 3 ([] : List ℕ) := by sorry
theorem normal_8_3_N_second_wins : NormalLoss 8 3 ([] : List ℕ) := by sorry
theorem normal_5_3_N_first_wins : NormalWin 5 3 ([] : List ℕ) := by sorry
theorem normal_7_3_N_first_wins : NormalWin 7 3 ([] : List ℕ) := by sorry
theorem normal_9_3_N_first_wins : NormalWin 9 3 ([] : List ℕ) := by sorry
theorem misere_4_4_Z_first_wins : MisereWin 4 4 ([] : List ℤ) := by sorry
theorem misere_4_4_N_first_wins : MisereWin 4 4 ([] : List ℕ) := by sorry
theorem normal_5_5_Z_first_wins : NormalWin 5 5 ([] : List ℤ) := by sorry
theorem normal_4_4_N_first_wins : NormalWin 4 4 ([] : List ℕ) := by sorry
theorem normal_5_4_N_first_wins : NormalWin 5 4 ([] : List ℕ) := by sorry
theorem normal_6_4_N_first_wins : NormalWin 6 4 ([] : List ℕ) := by sorry
theorem normal_5_5_N_first_wins : NormalWin 5 5 ([] : List ℕ) := by sorry
theorem normal_7_4_N_first_wins : NormalWin 7 4 ([] : List ℕ) := by sorry
theorem normal_8_4_N_first_wins : NormalWin 8 4 ([] : List ℕ) := by sorry
theorem normal_10_3_N_second_wins : NormalLoss 10 3 ([] : List ℕ) := by sorry
theorem misere_5_5_Z_first_wins : MisereWin 5 5 ([] : List ℤ) := by sorry
theorem misere_5_5_N_first_wins : MisereWin 5 5 ([] : List ℕ) := by sorry
theorem misere_7_4_Z_first_wins : MisereWin 7 4 ([] : List ℤ) := by sorry
theorem misere_8_4_Z_first_wins : MisereWin 8 4 ([] : List ℤ) := by sorry
theorem misere_8_4_Z_no_winning_reply (x : ℤ) (hx : x ≠ 0) :
    MisereWin 8 4 ([0, x] : List ℤ) := by sorry
theorem misere_7_4_N_first_wins : MisereWin 7 4 ([] : List ℕ) := by sorry
theorem misere_4_4_Z_no_winning_reply (x : ℤ) (hx : x ≠ 0) :
    MisereWin 4 4 ([0, x] : List ℤ) := by sorry
theorem misere_5_4_Z_winning_replies (x : ℤ) (hx : x ≠ 0) :
    (x ∈ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereLoss 5 4 ([0, x] : List ℤ)) ∧
    (x ∉ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereWin 5 4 ([0, x] : List ℤ)) := by sorry
theorem misere_7_4_Z_no_winning_reply (x : ℤ) (hx : x ≠ 0) :
    MisereWin 7 4 ([0, x] : List ℤ) := by sorry
theorem misere_6_4_Z_winning_replies (x : ℤ) (hx : x ≠ 0) :
    ((x ≤ -6 ∨ 6 ≤ x) → MisereLoss 6 4 ([0, x] : List ℤ)) ∧
    (¬ (x ≤ -6 ∨ 6 ≤ x) → MisereWin 6 4 ([0, x] : List ℤ)) := by sorry
theorem misere_5_4_fin_ge_34 (n : ℕ) (hn : 34 ≤ n) :
    MisereWin 5 4 ([] : List (Fin n)) := by sorry
theorem misere_6_4_fin_ge_55 (n : ℕ) (hn : 55 ≤ n) :
    MisereWin 6 4 ([] : List (Fin n)) := by sorry
theorem all_4_headline_theorems_complete :
    ((MisereWin 5 4 ([] : List ℚ) ∧ MisereLoss 5 4 ([] : List ℤ) ∧ MisereLoss 5 4 ([] : List ℕ)) ∧
     (NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℤ))) ∧
    (NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℤ) ∧ NormalLoss 6 5 ([] : List ℕ)) ∧
    (MisereWin 6 4 ([] : List ℚ) ∧ MisereWin 6 4 ([] : List ℕ) ∧ MisereLoss 6 4 ([] : List ℤ)) ∧
    (NormalWin 7 5 ([] : List ℚ) ∧ NormalWin 7 5 ([] : List ℕ) ∧ NormalLoss 7 5 ([] : List ℤ)) := by sorry
theorem prop_grid_misere_d3_complete :
    (MisereWin 3 3 ([] : List ℚ) ∧ MisereWin 3 3 ([] : List ℕ) ∧ MisereWin 3 3 ([] : List ℤ)) ∧
    (MisereWin 4 3 ([] : List ℚ) ∧ MisereWin 4 3 ([] : List ℕ) ∧ MisereWin 4 3 ([] : List ℤ)) ∧
    (MisereWin 5 3 ([] : List ℚ) ∧ MisereWin 5 3 ([] : List ℕ) ∧ MisereWin 5 3 ([] : List ℤ)) ∧
    (MisereWin 6 3 ([] : List ℚ) ∧ MisereWin 6 3 ([] : List ℕ) ∧ MisereWin 6 3 ([] : List ℤ)) ∧
    (MisereWin 7 3 ([] : List ℚ) ∧ MisereWin 7 3 ([] : List ℕ) ∧ MisereWin 7 3 ([] : List ℤ)) ∧
    (MisereWin 8 3 ([] : List ℚ) ∧ MisereWin 8 3 ([] : List ℕ) ∧ MisereWin 8 3 ([] : List ℤ)) ∧
    (MisereWin 9 3 ([] : List ℚ) ∧ MisereWin 9 3 ([] : List ℕ) ∧ MisereWin 9 3 ([] : List ℤ)) ∧
    (MisereWin 10 3 ([] : List ℚ) ∧ MisereWin 10 3 ([] : List ℕ) ∧ MisereWin 10 3 ([] : List ℤ)) := by sorry
theorem prop_grid_normal_d3_complete :
    (NormalWin 3 3 ([] : List ℚ) ∧ NormalWin 3 3 ([] : List ℕ) ∧ NormalWin 3 3 ([] : List ℤ)) ∧
    (NormalLoss 4 3 ([] : List ℚ) ∧ NormalLoss 4 3 ([] : List ℕ) ∧ NormalLoss 4 3 ([] : List ℤ)) ∧
    (NormalWin 5 3 ([] : List ℚ) ∧ NormalWin 5 3 ([] : List ℕ) ∧ NormalWin 5 3 ([] : List ℤ)) ∧
    (NormalLoss 6 3 ([] : List ℚ) ∧ NormalLoss 6 3 ([] : List ℕ) ∧ NormalLoss 6 3 ([] : List ℤ)) ∧
    (NormalWin 7 3 ([] : List ℚ) ∧ NormalWin 7 3 ([] : List ℕ) ∧ NormalWin 7 3 ([] : List ℤ)) ∧
    (NormalLoss 8 3 ([] : List ℚ) ∧ NormalLoss 8 3 ([] : List ℕ) ∧ NormalLoss 8 3 ([] : List ℤ)) ∧
    (NormalWin 9 3 ([] : List ℚ) ∧ NormalWin 9 3 ([] : List ℕ) ∧ NormalWin 9 3 ([] : List ℤ)) ∧
    (NormalLoss 10 3 ([] : List ℚ) ∧ NormalLoss 10 3 ([] : List ℕ) ∧ NormalLoss 10 3 ([] : List ℤ)) := by sorry
theorem prop_grid_normal_d4_complete :
    (NormalWin 4 4 ([] : List ℚ) ∧ NormalWin 4 4 ([] : List ℕ) ∧ NormalWin 4 4 ([] : List ℤ)) ∧
    (NormalWin 5 4 ([] : List ℚ) ∧ NormalWin 5 4 ([] : List ℕ) ∧ NormalWin 5 4 ([] : List ℤ)) ∧
    (NormalWin 6 4 ([] : List ℚ) ∧ NormalWin 6 4 ([] : List ℕ) ∧ NormalWin 6 4 ([] : List ℤ)) ∧
    (NormalWin 7 4 ([] : List ℚ) ∧ NormalWin 7 4 ([] : List ℕ) ∧ NormalWin 7 4 ([] : List ℤ)) ∧
    (NormalWin 8 4 ([] : List ℚ) ∧ NormalWin 8 4 ([] : List ℕ) ∧ NormalWin 8 4 ([] : List ℤ)) := by sorry
theorem prop_grid_normal_d5_complete :
    (NormalWin 5 5 ([] : List ℚ) ∧ NormalWin 5 5 ([] : List ℕ) ∧ NormalWin 5 5 ([] : List ℤ)) ∧
    (NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℕ) ∧ NormalLoss 6 5 ([] : List ℤ)) ∧
    (NormalWin 7 5 ([] : List ℚ) ∧ NormalWin 7 5 ([] : List ℕ) ∧ NormalLoss 7 5 ([] : List ℤ)) := by sorry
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
     MisereWin 6 5 ([] : List ℚ)) := by sorry
theorem prop_second_moves_Z_4_to_8 (x : ℤ) (hx : x ≠ 0) :
    MisereWin 4 4 ([0, x] : List ℤ) ∧
    ((x ∈ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereLoss 5 4 ([0, x] : List ℤ)) ∧
     (x ∉ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereWin 5 4 ([0, x] : List ℤ))) ∧
    (((x ≤ -6 ∨ 6 ≤ x) → MisereLoss 6 4 ([0, x] : List ℤ)) ∧
     (¬ (x ≤ -6 ∨ 6 ≤ x) → MisereWin 6 4 ([0, x] : List ℤ))) ∧
    MisereWin 7 4 ([0, x] : List ℤ) ∧
    MisereWin 8 4 ([0, x] : List ℤ) := by sorry
theorem prop_finite_decks_misere_54_64 :
    (∀ n : ℕ, 34 ≤ n → MisereWin 5 4 ([] : List (Fin n))) ∧
    (∀ n : ℕ, 55 ≤ n → MisereWin 6 4 ([] : List (Fin n))) := by sorry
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
     (∀ n : ℕ, 55 ≤ n → MisereWin 6 4 ([] : List (Fin n)))) := by sorry

def cap1 (a d f g : ℕ) : ℕ :=
  if f + 1 < a ∧ g + 1 < d then
    2 * Nat.choose ((a - f - 1) + (d - g - 1)) (a - f - 1) - 1
  else 1

theorem cap1_dead {a d f g : ℕ} (h : ¬ (f + 1 < a ∧ g + 1 < d)) : cap1 a d f g = 1 := by sorry
theorem cap1_eq_two_mul_cap_add_one (a d f g : ℕ) :
    cap1 a d f g = 2 * cap a d f g + 1 := by sorry
theorem cap1_pos (a d f g : ℕ) : 1 ≤ cap1 a d f g := by sorry
theorem cap1_recurrence {a d f g : ℕ} (hf : f + 1 < a) (hg : g + 1 < d) :
    cap1 a d f g = cap1 a d (f + 1) g + cap1 a d f (g + 1) + 1 := by sorry
theorem cap1_anti_left {a d f g : ℕ} : cap1 a d (f + 1) g ≤ cap1 a d f g := by sorry
theorem cap1_anti_right {a d f g : ℕ} : cap1 a d f (g + 1) ≤ cap1 a d f g := by sorry
theorem cap1_anti {a d f₁ g₁ f₂ g₂ : ℕ} (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    cap1 a d f₂ g₂ ≤ cap1 a d f₁ g₁ := by sorry
theorem cap1_ge_erdos_szekeres {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) :
    (a - 1) * (d - 1) + 1 ≤ cap1 a d 0 0 := by sorry
theorem cap1_6_5_zero_zero : cap1 6 5 0 0 = 251 := by sorry

theorem normal_fintype_determinacy {α : Type*} [LinearOrder α] [Fintype α]
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hcard : (a - 1) * (d - 1) + 1 ≤ Fintype.card α)
    {r : List α} (hnodup : r.Nodup) (hnt : ¬ IsTerminal a d r) :
    NormalWin a d r ∨ NormalLoss a d r := by sorry
theorem normal_fin_determinacy {a d n : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hn : (a - 1) * (d - 1) + 1 ≤ n)
    {r : List (Fin n)} (hnodup : r.Nodup) (hnt : ¬ IsTerminal a d r) :
    NormalWin a d r ∨ NormalLoss a d r := by sorry
theorem normal_fin_nil_determinacy {a d n : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hn : (a - 1) * (d - 1) + 1 ≤ n) :
    NormalWin a d ([] : List (Fin n)) ∨ NormalLoss a d ([] : List (Fin n)) := by sorry
theorem normalLoss_fin_iff_not_normalWin {a d n : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hn : (a - 1) * (d - 1) + 1 ≤ n)
    {r : List (Fin n)} (hnodup : r.Nodup) (hnt : ¬ IsTerminal a d r) :
    NormalLoss a d r ↔ ¬ NormalWin a d r := by sorry

theorem normal_fin_ge_cap1_equiv {a d n m : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hn : cap1 a d 0 0 ≤ n) (hm : cap1 a d 0 0 ≤ m) :
    (NormalWin a d ([] : List (Fin n)) ↔ NormalWin a d ([] : List (Fin m))) ∧
    (NormalLoss a d ([] : List (Fin n)) ↔ NormalLoss a d ([] : List (Fin m))) := by sorry
theorem normal_fin_ge_cap1_iff {a d n : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hn : cap1 a d 0 0 ≤ n) :
    (NormalWin a d ([] : List (Fin n)) ↔ NormalWin a d ([] : List (Fin (cap1 a d 0 0)))) ∧
    (NormalLoss a d ([] : List (Fin n)) ↔ NormalLoss a d ([] : List (Fin (cap1 a d 0 0)))) := by sorry
theorem normal_6_5_fin_ge_251_iff {n : ℕ} (hn : 251 ≤ n) :
    (NormalWin 6 5 ([] : List (Fin n)) ↔ NormalWin 6 5 ([] : List (Fin 251))) ∧
    (NormalLoss 6 5 ([] : List (Fin n)) ↔ NormalLoss 6 5 ([] : List (Fin 251))) := by sorry

def capSF (a d f g : ℕ) : ℕ :=
  if f + 1 < a ∧ g + 1 < d then
    Nat.choose ((a - 1 - f) + (d - 1 - g)) (a - 1 - f) -
    Nat.choose ((a - 1 - f) + (d - 1 - g) - 2) (a - 1 - f - 1) - 1
  else 0

theorem capSF_dead {a d f g : ℕ} (h : ¬ (f + 1 < a ∧ g + 1 < d)) : capSF a d f g = 0 := by sorry
theorem capSF_corner {a d f g : ℕ} (hf : f + 2 = a) (hg : g + 2 = d) : capSF a d f g = 0 := by sorry
theorem capSF_pos_iff {a d f g : ℕ} :
    1 ≤ capSF a d f g ↔ f + 1 < a ∧ g + 1 < d ∧ ¬ (f + 2 = a ∧ g + 2 = d) := by sorry
theorem capSF_recurrence {a d f g : ℕ} (hpos : 1 ≤ capSF a d f g) :
    capSF a d f g = capSF a d (f + 1) g + capSF a d f (g + 1) + 1 := by sorry
theorem capSF_anti {a d f₁ g₁ f₂ g₂ : ℕ} (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    capSF a d f₂ g₂ ≤ capSF a d f₁ g₁ := by sorry
theorem capSF_6_5_zero_zero : capSF 6 5 0 0 = 90 := by sorry

theorem normal_6_5_fin_ge_90 (n : ℕ) (hn : 90 ≤ n) :
    NormalWin 6 5 ([] : List (Fin n)) := by sorry
theorem normal_6_5_fin_ge_251 (n : ℕ) (hn : 251 ≤ n) :
    NormalWin 6 5 ([] : List (Fin n)) := by sorry
theorem prop_finite_decks_complete :
    (∀ n : ℕ, 34 ≤ n → MisereWin 5 4 ([] : List (Fin n))) ∧
    (∀ n : ℕ, 55 ≤ n → MisereWin 6 4 ([] : List (Fin n))) ∧
    (∀ n : ℕ, 90 ≤ n → NormalWin 6 5 ([] : List (Fin n))) ∧
    (∀ n : ℕ, 251 ≤ n → NormalWin 6 5 ([] : List (Fin n))) := by sorry


universe u

mutual
  inductive Misere3Win {α : Type u} [LinearOrder α] (a d : ℕ) : List α → Prop
    | mk {r : List α} (v : α) (hv : v ∉ r) (hnt : ¬ IsTerminal a d (r ++ [v]))
        (hloss : Misere3Loss a d (r ++ [v])) : Misere3Win a d r

  inductive Misere3Loss {α : Type u} [LinearOrder α] (a d : ℕ) : List α → Prop
    | mk {r : List α} (hne : ∃ v : α, v ∉ r)
        (hwin : ∀ v : α, v ∉ r → ¬ IsTerminal a d (r ++ [v]) →
          Misere3Win a d (r ++ [v])) : Misere3Loss a d r
end

def Misere3Draw {α : Type*} [LinearOrder α] (a d : ℕ) (r : List α) : Prop :=
  ¬ Misere3Win a d r ∧ ¬ Misere3Loss a d r

theorem misere3_iff_misere_of_card_ge {α : Type*} [LinearOrder α] [Fintype α]
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hcard : (a - 1) * (d - 1) + 1 ≤ Fintype.card α)
    {r : List α} (hnd : r.Nodup) (hnt : ¬ IsTerminal a d r) :
    (Misere3Win a d r ↔ MisereWin a d r) ∧ (Misere3Loss a d r ↔ MisereLoss a d r) := by sorry
theorem misere_8_4_N_first_wins : MisereWin 8 4 ([] : List ℕ) := by sorry
theorem misere_6_5_Z_first_wins : MisereWin 6 5 ([] : List ℤ) := by sorry
theorem misere_6_5_Z_no_winning_reply (x : ℤ) (hx : x ≠ 0) :
    MisereWin 6 5 ([0, x] : List ℤ) := by sorry
theorem misere_6_5_N_first_wins : MisereWin 6 5 ([] : List ℕ) := by sorry
theorem misere_9_4_Z_second_wins : MisereLoss 9 4 ([] : List ℤ) := by sorry
theorem not_misere_9_4_Z_first_wins : ¬ MisereWin 9 4 ([] : List ℤ) := by sorry
theorem misere_9_4_N_second_wins : MisereLoss 9 4 ([] : List ℕ) := by sorry
theorem not_misere_9_4_N_first_wins : ¬ MisereWin 9 4 ([] : List ℕ) := by sorry
theorem misere_10_4_N_first_wins : MisereWin 10 4 ([] : List ℕ) := by sorry
theorem misere_9_4_Z_winning_replies (x : ℤ) (hx : x ≠ 0) :
    ((x ∈ ([-6, -5, -4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereLoss 9 4 ([0, x] : List ℤ)) ∧
     (x ∉ ([-6, -5, -4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereWin 9 4 ([0, x] : List ℤ))) := by sorry
theorem fin3_misere_3_3_le_20 :
    Misere3Draw 3 3 ([] : List (Fin 1)) ∧ Misere3Draw 3 3 ([] : List (Fin 2)) ∧ Misere3Draw 3 3 ([] : List (Fin 3)) ∧ Misere3Win 3 3 ([] : List (Fin 4)) ∧ Misere3Win 3 3 ([] : List (Fin 5)) ∧ Misere3Win 3 3 ([] : List (Fin 6)) ∧ Misere3Win 3 3 ([] : List (Fin 7)) ∧ Misere3Win 3 3 ([] : List (Fin 8)) ∧ Misere3Win 3 3 ([] : List (Fin 9)) ∧ Misere3Win 3 3 ([] : List (Fin 10)) ∧ Misere3Win 3 3 ([] : List (Fin 11)) ∧ Misere3Win 3 3 ([] : List (Fin 12)) ∧ Misere3Win 3 3 ([] : List (Fin 13)) ∧ Misere3Win 3 3 ([] : List (Fin 14)) ∧ Misere3Win 3 3 ([] : List (Fin 15)) ∧ Misere3Win 3 3 ([] : List (Fin 16)) ∧ Misere3Win 3 3 ([] : List (Fin 17)) ∧ Misere3Win 3 3 ([] : List (Fin 18)) ∧ Misere3Win 3 3 ([] : List (Fin 19)) ∧ Misere3Win 3 3 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_4_3_le_20 :
    Misere3Draw 4 3 ([] : List (Fin 1)) ∧ Misere3Draw 4 3 ([] : List (Fin 2)) ∧ Misere3Draw 4 3 ([] : List (Fin 3)) ∧ Misere3Draw 4 3 ([] : List (Fin 4)) ∧ Misere3Loss 4 3 ([] : List (Fin 5)) ∧ Misere3Win 4 3 ([] : List (Fin 6)) ∧ Misere3Win 4 3 ([] : List (Fin 7)) ∧ Misere3Win 4 3 ([] : List (Fin 8)) ∧ Misere3Win 4 3 ([] : List (Fin 9)) ∧ Misere3Win 4 3 ([] : List (Fin 10)) ∧ Misere3Win 4 3 ([] : List (Fin 11)) ∧ Misere3Win 4 3 ([] : List (Fin 12)) ∧ Misere3Win 4 3 ([] : List (Fin 13)) ∧ Misere3Win 4 3 ([] : List (Fin 14)) ∧ Misere3Win 4 3 ([] : List (Fin 15)) ∧ Misere3Win 4 3 ([] : List (Fin 16)) ∧ Misere3Win 4 3 ([] : List (Fin 17)) ∧ Misere3Win 4 3 ([] : List (Fin 18)) ∧ Misere3Win 4 3 ([] : List (Fin 19)) ∧ Misere3Win 4 3 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_5_3_le_20 :
    Misere3Draw 5 3 ([] : List (Fin 1)) ∧ Misere3Draw 5 3 ([] : List (Fin 2)) ∧ Misere3Draw 5 3 ([] : List (Fin 3)) ∧ Misere3Draw 5 3 ([] : List (Fin 4)) ∧ Misere3Draw 5 3 ([] : List (Fin 5)) ∧ Misere3Win 5 3 ([] : List (Fin 6)) ∧ Misere3Loss 5 3 ([] : List (Fin 7)) ∧ Misere3Loss 5 3 ([] : List (Fin 8)) ∧ Misere3Loss 5 3 ([] : List (Fin 9)) ∧ Misere3Win 5 3 ([] : List (Fin 10)) ∧ Misere3Win 5 3 ([] : List (Fin 11)) ∧ Misere3Win 5 3 ([] : List (Fin 12)) ∧ Misere3Win 5 3 ([] : List (Fin 13)) ∧ Misere3Win 5 3 ([] : List (Fin 14)) ∧ Misere3Win 5 3 ([] : List (Fin 15)) ∧ Misere3Win 5 3 ([] : List (Fin 16)) ∧ Misere3Win 5 3 ([] : List (Fin 17)) ∧ Misere3Win 5 3 ([] : List (Fin 18)) ∧ Misere3Win 5 3 ([] : List (Fin 19)) ∧ Misere3Win 5 3 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_6_3_le_20 :
    Misere3Draw 6 3 ([] : List (Fin 1)) ∧ Misere3Draw 6 3 ([] : List (Fin 2)) ∧ Misere3Draw 6 3 ([] : List (Fin 3)) ∧ Misere3Draw 6 3 ([] : List (Fin 4)) ∧ Misere3Draw 6 3 ([] : List (Fin 5)) ∧ Misere3Draw 6 3 ([] : List (Fin 6)) ∧ Misere3Draw 6 3 ([] : List (Fin 7)) ∧ Misere3Win 6 3 ([] : List (Fin 8)) ∧ Misere3Win 6 3 ([] : List (Fin 9)) ∧ Misere3Win 6 3 ([] : List (Fin 10)) ∧ Misere3Win 6 3 ([] : List (Fin 11)) ∧ Misere3Win 6 3 ([] : List (Fin 12)) ∧ Misere3Win 6 3 ([] : List (Fin 13)) ∧ Misere3Win 6 3 ([] : List (Fin 14)) ∧ Misere3Win 6 3 ([] : List (Fin 15)) ∧ Misere3Win 6 3 ([] : List (Fin 16)) ∧ Misere3Win 6 3 ([] : List (Fin 17)) ∧ Misere3Win 6 3 ([] : List (Fin 18)) ∧ Misere3Win 6 3 ([] : List (Fin 19)) ∧ Misere3Win 6 3 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_7_3_le_20 :
    Misere3Draw 7 3 ([] : List (Fin 1)) ∧ Misere3Draw 7 3 ([] : List (Fin 2)) ∧ Misere3Draw 7 3 ([] : List (Fin 3)) ∧ Misere3Draw 7 3 ([] : List (Fin 4)) ∧ Misere3Draw 7 3 ([] : List (Fin 5)) ∧ Misere3Draw 7 3 ([] : List (Fin 6)) ∧ Misere3Draw 7 3 ([] : List (Fin 7)) ∧ Misere3Draw 7 3 ([] : List (Fin 8)) ∧ Misere3Loss 7 3 ([] : List (Fin 9)) ∧ Misere3Win 7 3 ([] : List (Fin 10)) ∧ Misere3Win 7 3 ([] : List (Fin 11)) ∧ Misere3Win 7 3 ([] : List (Fin 12)) ∧ Misere3Win 7 3 ([] : List (Fin 13)) ∧ Misere3Win 7 3 ([] : List (Fin 14)) ∧ Misere3Win 7 3 ([] : List (Fin 15)) ∧ Misere3Win 7 3 ([] : List (Fin 16)) ∧ Misere3Win 7 3 ([] : List (Fin 17)) ∧ Misere3Win 7 3 ([] : List (Fin 18)) ∧ Misere3Win 7 3 ([] : List (Fin 19)) ∧ Misere3Win 7 3 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_8_3_le_20 :
    Misere3Draw 8 3 ([] : List (Fin 1)) ∧ Misere3Draw 8 3 ([] : List (Fin 2)) ∧ Misere3Draw 8 3 ([] : List (Fin 3)) ∧ Misere3Draw 8 3 ([] : List (Fin 4)) ∧ Misere3Draw 8 3 ([] : List (Fin 5)) ∧ Misere3Draw 8 3 ([] : List (Fin 6)) ∧ Misere3Draw 8 3 ([] : List (Fin 7)) ∧ Misere3Draw 8 3 ([] : List (Fin 8)) ∧ Misere3Draw 8 3 ([] : List (Fin 9)) ∧ Misere3Win 8 3 ([] : List (Fin 10)) ∧ Misere3Loss 8 3 ([] : List (Fin 11)) ∧ Misere3Loss 8 3 ([] : List (Fin 12)) ∧ Misere3Win 8 3 ([] : List (Fin 13)) ∧ Misere3Win 8 3 ([] : List (Fin 14)) ∧ Misere3Win 8 3 ([] : List (Fin 15)) ∧ Misere3Win 8 3 ([] : List (Fin 16)) ∧ Misere3Win 8 3 ([] : List (Fin 17)) ∧ Misere3Win 8 3 ([] : List (Fin 18)) ∧ Misere3Win 8 3 ([] : List (Fin 19)) ∧ Misere3Win 8 3 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_9_3_le_20 :
    Misere3Draw 9 3 ([] : List (Fin 1)) ∧ Misere3Draw 9 3 ([] : List (Fin 2)) ∧ Misere3Draw 9 3 ([] : List (Fin 3)) ∧ Misere3Draw 9 3 ([] : List (Fin 4)) ∧ Misere3Draw 9 3 ([] : List (Fin 5)) ∧ Misere3Draw 9 3 ([] : List (Fin 6)) ∧ Misere3Draw 9 3 ([] : List (Fin 7)) ∧ Misere3Draw 9 3 ([] : List (Fin 8)) ∧ Misere3Draw 9 3 ([] : List (Fin 9)) ∧ Misere3Draw 9 3 ([] : List (Fin 10)) ∧ Misere3Draw 9 3 ([] : List (Fin 11)) ∧ Misere3Win 9 3 ([] : List (Fin 12)) ∧ Misere3Win 9 3 ([] : List (Fin 13)) ∧ Misere3Win 9 3 ([] : List (Fin 14)) ∧ Misere3Win 9 3 ([] : List (Fin 15)) ∧ Misere3Win 9 3 ([] : List (Fin 16)) ∧ Misere3Win 9 3 ([] : List (Fin 17)) ∧ Misere3Win 9 3 ([] : List (Fin 18)) ∧ Misere3Win 9 3 ([] : List (Fin 19)) ∧ Misere3Win 9 3 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_4_4_le_20 :
    Misere3Draw 4 4 ([] : List (Fin 1)) ∧ Misere3Draw 4 4 ([] : List (Fin 2)) ∧ Misere3Draw 4 4 ([] : List (Fin 3)) ∧ Misere3Draw 4 4 ([] : List (Fin 4)) ∧ Misere3Draw 4 4 ([] : List (Fin 5)) ∧ Misere3Win 4 4 ([] : List (Fin 6)) ∧ Misere3Loss 4 4 ([] : List (Fin 7)) ∧ Misere3Win 4 4 ([] : List (Fin 8)) ∧ Misere3Win 4 4 ([] : List (Fin 9)) ∧ Misere3Win 4 4 ([] : List (Fin 10)) ∧ Misere3Win 4 4 ([] : List (Fin 11)) ∧ Misere3Win 4 4 ([] : List (Fin 12)) ∧ Misere3Win 4 4 ([] : List (Fin 13)) ∧ Misere3Win 4 4 ([] : List (Fin 14)) ∧ Misere3Win 4 4 ([] : List (Fin 15)) ∧ Misere3Win 4 4 ([] : List (Fin 16)) ∧ Misere3Win 4 4 ([] : List (Fin 17)) ∧ Misere3Win 4 4 ([] : List (Fin 18)) ∧ Misere3Win 4 4 ([] : List (Fin 19)) ∧ Misere3Win 4 4 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_5_4_le_20 :
    Misere3Draw 5 4 ([] : List (Fin 1)) ∧ Misere3Draw 5 4 ([] : List (Fin 2)) ∧ Misere3Draw 5 4 ([] : List (Fin 3)) ∧ Misere3Draw 5 4 ([] : List (Fin 4)) ∧ Misere3Draw 5 4 ([] : List (Fin 5)) ∧ Misere3Draw 5 4 ([] : List (Fin 6)) ∧ Misere3Draw 5 4 ([] : List (Fin 7)) ∧ Misere3Win 5 4 ([] : List (Fin 8)) ∧ Misere3Win 5 4 ([] : List (Fin 9)) ∧ Misere3Win 5 4 ([] : List (Fin 10)) ∧ Misere3Loss 5 4 ([] : List (Fin 11)) ∧ Misere3Win 5 4 ([] : List (Fin 12)) ∧ Misere3Win 5 4 ([] : List (Fin 13)) ∧ Misere3Win 5 4 ([] : List (Fin 14)) ∧ Misere3Win 5 4 ([] : List (Fin 15)) ∧ Misere3Win 5 4 ([] : List (Fin 16)) ∧ Misere3Win 5 4 ([] : List (Fin 17)) ∧ Misere3Win 5 4 ([] : List (Fin 18)) ∧ Misere3Win 5 4 ([] : List (Fin 19)) ∧ Misere3Win 5 4 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_6_4_le_20 :
    Misere3Draw 6 4 ([] : List (Fin 1)) ∧ Misere3Draw 6 4 ([] : List (Fin 2)) ∧ Misere3Draw 6 4 ([] : List (Fin 3)) ∧ Misere3Draw 6 4 ([] : List (Fin 4)) ∧ Misere3Draw 6 4 ([] : List (Fin 5)) ∧ Misere3Draw 6 4 ([] : List (Fin 6)) ∧ Misere3Draw 6 4 ([] : List (Fin 7)) ∧ Misere3Draw 6 4 ([] : List (Fin 8)) ∧ Misere3Draw 6 4 ([] : List (Fin 9)) ∧ Misere3Win 6 4 ([] : List (Fin 10)) ∧ Misere3Loss 6 4 ([] : List (Fin 11)) ∧ Misere3Win 6 4 ([] : List (Fin 12)) ∧ Misere3Loss 6 4 ([] : List (Fin 13)) ∧ Misere3Loss 6 4 ([] : List (Fin 14)) ∧ Misere3Win 6 4 ([] : List (Fin 15)) ∧ Misere3Win 6 4 ([] : List (Fin 16)) ∧ Misere3Win 6 4 ([] : List (Fin 17)) ∧ Misere3Win 6 4 ([] : List (Fin 18)) ∧ Misere3Win 6 4 ([] : List (Fin 19)) ∧ Misere3Win 6 4 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_7_4_le_20 :
    Misere3Draw 7 4 ([] : List (Fin 1)) ∧ Misere3Draw 7 4 ([] : List (Fin 2)) ∧ Misere3Draw 7 4 ([] : List (Fin 3)) ∧ Misere3Draw 7 4 ([] : List (Fin 4)) ∧ Misere3Draw 7 4 ([] : List (Fin 5)) ∧ Misere3Draw 7 4 ([] : List (Fin 6)) ∧ Misere3Draw 7 4 ([] : List (Fin 7)) ∧ Misere3Draw 7 4 ([] : List (Fin 8)) ∧ Misere3Draw 7 4 ([] : List (Fin 9)) ∧ Misere3Win 7 4 ([] : List (Fin 10)) ∧ Misere3Loss 7 4 ([] : List (Fin 11)) ∧ Misere3Win 7 4 ([] : List (Fin 12)) ∧ Misere3Win 7 4 ([] : List (Fin 13)) ∧ Misere3Win 7 4 ([] : List (Fin 14)) ∧ Misere3Win 7 4 ([] : List (Fin 15)) ∧ Misere3Win 7 4 ([] : List (Fin 16)) ∧ Misere3Win 7 4 ([] : List (Fin 17)) ∧ Misere3Win 7 4 ([] : List (Fin 18)) ∧ Misere3Win 7 4 ([] : List (Fin 19)) ∧ Misere3Win 7 4 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_8_4_le_20 :
    Misere3Draw 8 4 ([] : List (Fin 1)) ∧ Misere3Draw 8 4 ([] : List (Fin 2)) ∧ Misere3Draw 8 4 ([] : List (Fin 3)) ∧ Misere3Draw 8 4 ([] : List (Fin 4)) ∧ Misere3Draw 8 4 ([] : List (Fin 5)) ∧ Misere3Draw 8 4 ([] : List (Fin 6)) ∧ Misere3Draw 8 4 ([] : List (Fin 7)) ∧ Misere3Draw 8 4 ([] : List (Fin 8)) ∧ Misere3Draw 8 4 ([] : List (Fin 9)) ∧ Misere3Draw 8 4 ([] : List (Fin 10)) ∧ Misere3Draw 8 4 ([] : List (Fin 11)) ∧ Misere3Win 8 4 ([] : List (Fin 12)) ∧ Misere3Win 8 4 ([] : List (Fin 13)) ∧ Misere3Win 8 4 ([] : List (Fin 14)) ∧ Misere3Draw 8 4 ([] : List (Fin 15)) ∧ Misere3Win 8 4 ([] : List (Fin 16)) ∧ Misere3Win 8 4 ([] : List (Fin 17)) ∧ Misere3Win 8 4 ([] : List (Fin 18)) ∧ Misere3Win 8 4 ([] : List (Fin 19)) ∧ Misere3Loss 8 4 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_9_4_le_20 :
    Misere3Draw 9 4 ([] : List (Fin 1)) ∧ Misere3Draw 9 4 ([] : List (Fin 2)) ∧ Misere3Draw 9 4 ([] : List (Fin 3)) ∧ Misere3Draw 9 4 ([] : List (Fin 4)) ∧ Misere3Draw 9 4 ([] : List (Fin 5)) ∧ Misere3Draw 9 4 ([] : List (Fin 6)) ∧ Misere3Draw 9 4 ([] : List (Fin 7)) ∧ Misere3Draw 9 4 ([] : List (Fin 8)) ∧ Misere3Draw 9 4 ([] : List (Fin 9)) ∧ Misere3Draw 9 4 ([] : List (Fin 10)) ∧ Misere3Draw 9 4 ([] : List (Fin 11)) ∧ Misere3Draw 9 4 ([] : List (Fin 12)) ∧ Misere3Draw 9 4 ([] : List (Fin 13)) ∧ Misere3Win 9 4 ([] : List (Fin 14)) ∧ Misere3Loss 9 4 ([] : List (Fin 15)) ∧ Misere3Win 9 4 ([] : List (Fin 16)) ∧ Misere3Loss 9 4 ([] : List (Fin 17)) ∧ Misere3Win 9 4 ([] : List (Fin 18)) ∧ Misere3Win 9 4 ([] : List (Fin 19)) ∧ Misere3Draw 9 4 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_5_5_le_20 :
    Misere3Draw 5 5 ([] : List (Fin 1)) ∧ Misere3Draw 5 5 ([] : List (Fin 2)) ∧ Misere3Draw 5 5 ([] : List (Fin 3)) ∧ Misere3Draw 5 5 ([] : List (Fin 4)) ∧ Misere3Draw 5 5 ([] : List (Fin 5)) ∧ Misere3Draw 5 5 ([] : List (Fin 6)) ∧ Misere3Draw 5 5 ([] : List (Fin 7)) ∧ Misere3Draw 5 5 ([] : List (Fin 8)) ∧ Misere3Draw 5 5 ([] : List (Fin 9)) ∧ Misere3Draw 5 5 ([] : List (Fin 10)) ∧ Misere3Draw 5 5 ([] : List (Fin 11)) ∧ Misere3Win 5 5 ([] : List (Fin 12)) ∧ Misere3Loss 5 5 ([] : List (Fin 13)) ∧ Misere3Win 5 5 ([] : List (Fin 14)) ∧ Misere3Loss 5 5 ([] : List (Fin 15)) ∧ Misere3Win 5 5 ([] : List (Fin 16)) ∧ Misere3Win 5 5 ([] : List (Fin 17)) ∧ Misere3Win 5 5 ([] : List (Fin 18)) ∧ Misere3Win 5 5 ([] : List (Fin 19)) ∧ Misere3Win 5 5 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_6_5_le_20 :
    Misere3Draw 6 5 ([] : List (Fin 1)) ∧ Misere3Draw 6 5 ([] : List (Fin 2)) ∧ Misere3Draw 6 5 ([] : List (Fin 3)) ∧ Misere3Draw 6 5 ([] : List (Fin 4)) ∧ Misere3Draw 6 5 ([] : List (Fin 5)) ∧ Misere3Draw 6 5 ([] : List (Fin 6)) ∧ Misere3Draw 6 5 ([] : List (Fin 7)) ∧ Misere3Draw 6 5 ([] : List (Fin 8)) ∧ Misere3Draw 6 5 ([] : List (Fin 9)) ∧ Misere3Draw 6 5 ([] : List (Fin 10)) ∧ Misere3Draw 6 5 ([] : List (Fin 11)) ∧ Misere3Win 6 5 ([] : List (Fin 12)) ∧ Misere3Loss 6 5 ([] : List (Fin 13)) ∧ Misere3Win 6 5 ([] : List (Fin 14)) ∧ Misere3Win 6 5 ([] : List (Fin 15)) ∧ Misere3Win 6 5 ([] : List (Fin 16)) ∧ Misere3Loss 6 5 ([] : List (Fin 17)) ∧ Misere3Win 6 5 ([] : List (Fin 18)) ∧ Misere3Win 6 5 ([] : List (Fin 19)) ∧ Misere3Win 6 5 ([] : List (Fin 20)) := by sorry
theorem fin3_misere_7_5_le_20 :
    Misere3Draw 7 5 ([] : List (Fin 1)) ∧ Misere3Draw 7 5 ([] : List (Fin 2)) ∧ Misere3Draw 7 5 ([] : List (Fin 3)) ∧ Misere3Draw 7 5 ([] : List (Fin 4)) ∧ Misere3Draw 7 5 ([] : List (Fin 5)) ∧ Misere3Draw 7 5 ([] : List (Fin 6)) ∧ Misere3Draw 7 5 ([] : List (Fin 7)) ∧ Misere3Draw 7 5 ([] : List (Fin 8)) ∧ Misere3Draw 7 5 ([] : List (Fin 9)) ∧ Misere3Draw 7 5 ([] : List (Fin 10)) ∧ Misere3Draw 7 5 ([] : List (Fin 11)) ∧ Misere3Win 7 5 ([] : List (Fin 12)) ∧ Misere3Draw 7 5 ([] : List (Fin 13)) ∧ Misere3Win 7 5 ([] : List (Fin 14)) ∧ Misere3Loss 7 5 ([] : List (Fin 15)) ∧ Misere3Win 7 5 ([] : List (Fin 16)) ∧ Misere3Loss 7 5 ([] : List (Fin 17)) ∧ Misere3Win 7 5 ([] : List (Fin 18)) ∧ Misere3Win 7 5 ([] : List (Fin 19)) ∧ Misere3Loss 7 5 ([] : List (Fin 20)) := by sorry
theorem prop_fin3_misere_table_le_20 :
    (Misere3Draw 3 3 ([] : List (Fin 1)) ∧ Misere3Draw 3 3 ([] : List (Fin 2)) ∧ Misere3Draw 3 3 ([] : List (Fin 3)) ∧ Misere3Win 3 3 ([] : List (Fin 4)) ∧ Misere3Win 3 3 ([] : List (Fin 5)) ∧ Misere3Win 3 3 ([] : List (Fin 6)) ∧ Misere3Win 3 3 ([] : List (Fin 7)) ∧ Misere3Win 3 3 ([] : List (Fin 8)) ∧ Misere3Win 3 3 ([] : List (Fin 9)) ∧ Misere3Win 3 3 ([] : List (Fin 10)) ∧ Misere3Win 3 3 ([] : List (Fin 11)) ∧ Misere3Win 3 3 ([] : List (Fin 12)) ∧ Misere3Win 3 3 ([] : List (Fin 13)) ∧ Misere3Win 3 3 ([] : List (Fin 14)) ∧ Misere3Win 3 3 ([] : List (Fin 15)) ∧ Misere3Win 3 3 ([] : List (Fin 16)) ∧ Misere3Win 3 3 ([] : List (Fin 17)) ∧ Misere3Win 3 3 ([] : List (Fin 18)) ∧ Misere3Win 3 3 ([] : List (Fin 19)) ∧ Misere3Win 3 3 ([] : List (Fin 20))) ∧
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
    (Misere3Draw 7 5 ([] : List (Fin 1)) ∧ Misere3Draw 7 5 ([] : List (Fin 2)) ∧ Misere3Draw 7 5 ([] : List (Fin 3)) ∧ Misere3Draw 7 5 ([] : List (Fin 4)) ∧ Misere3Draw 7 5 ([] : List (Fin 5)) ∧ Misere3Draw 7 5 ([] : List (Fin 6)) ∧ Misere3Draw 7 5 ([] : List (Fin 7)) ∧ Misere3Draw 7 5 ([] : List (Fin 8)) ∧ Misere3Draw 7 5 ([] : List (Fin 9)) ∧ Misere3Draw 7 5 ([] : List (Fin 10)) ∧ Misere3Draw 7 5 ([] : List (Fin 11)) ∧ Misere3Win 7 5 ([] : List (Fin 12)) ∧ Misere3Draw 7 5 ([] : List (Fin 13)) ∧ Misere3Win 7 5 ([] : List (Fin 14)) ∧ Misere3Loss 7 5 ([] : List (Fin 15)) ∧ Misere3Win 7 5 ([] : List (Fin 16)) ∧ Misere3Loss 7 5 ([] : List (Fin 17)) ∧ Misere3Win 7 5 ([] : List (Fin 18)) ∧ Misere3Win 7 5 ([] : List (Fin 19)) ∧ Misere3Loss 7 5 ([] : List (Fin 20))) := by sorry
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
     MisereWin 6 5 ([] : List ℚ) ∧ MisereWin 6 5 ([] : List ℕ) ∧ MisereWin 6 5 ([] : List ℤ)) := by sorry
theorem prop_second_moves_Z_4_to_9 (x : ℤ) (hx : x ≠ 0) :
    MisereWin 4 4 ([0, x] : List ℤ) ∧
    ((x ∈ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereLoss 5 4 ([0, x] : List ℤ)) ∧
     (x ∉ ([-4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereWin 5 4 ([0, x] : List ℤ))) ∧
    (((x ≤ -6 ∨ 6 ≤ x) → MisereLoss 6 4 ([0, x] : List ℤ)) ∧
     (¬ (x ≤ -6 ∨ 6 ≤ x) → MisereWin 6 4 ([0, x] : List ℤ))) ∧
    MisereWin 7 4 ([0, x] : List ℤ) ∧
    MisereWin 8 4 ([0, x] : List ℤ) ∧
    ((x ∈ ([-6, -5, -4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereLoss 9 4 ([0, x] : List ℤ)) ∧
     (x ∉ ([-6, -5, -4, -3, -2, -1, 1, 2, 3] : List ℤ) → MisereWin 9 4 ([0, x] : List ℤ))) := by sorry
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
     (Misere3Draw 7 5 ([] : List (Fin 1)) ∧ Misere3Draw 7 5 ([] : List (Fin 2)) ∧ Misere3Draw 7 5 ([] : List (Fin 3)) ∧ Misere3Draw 7 5 ([] : List (Fin 4)) ∧ Misere3Draw 7 5 ([] : List (Fin 5)) ∧ Misere3Draw 7 5 ([] : List (Fin 6)) ∧ Misere3Draw 7 5 ([] : List (Fin 7)) ∧ Misere3Draw 7 5 ([] : List (Fin 8)) ∧ Misere3Draw 7 5 ([] : List (Fin 9)) ∧ Misere3Draw 7 5 ([] : List (Fin 10)) ∧ Misere3Draw 7 5 ([] : List (Fin 11)) ∧ Misere3Win 7 5 ([] : List (Fin 12)) ∧ Misere3Draw 7 5 ([] : List (Fin 13)) ∧ Misere3Win 7 5 ([] : List (Fin 14)) ∧ Misere3Loss 7 5 ([] : List (Fin 15)) ∧ Misere3Win 7 5 ([] : List (Fin 16)) ∧ Misere3Loss 7 5 ([] : List (Fin 17)) ∧ Misere3Win 7 5 ([] : List (Fin 18)) ∧ Misere3Win 7 5 ([] : List (Fin 19)) ∧ Misere3Loss 7 5 ([] : List (Fin 20)))) := by sorry

end RunGameZ
