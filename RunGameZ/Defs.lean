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

import Mathlib.Tactic

/-!
# Faithful Monotonic Sequence / Run Game Definitions and General Theorems

Formalizes the monotonic sequence (run) game of Harary–Sagan–West (1983) and
Albert–Aldred–Atkinson–Handley–Holton–McCaughan–Sagan (2009) on an arbitrary
linear order `α`:

- `HasIncRun a r`, `HasDecRun d r`, `IsTerminal a d r`: strictly increasing
  subsequence of length `a` or strictly decreasing subsequence of length `d`.
- `incEnd r v`, `decEnd r v`: exact card-label `(f, g)` for an unused card `v`,
  together with monotonicity, append/update laws, and terminal characterization.
- `erdos_szekeres_run`: Erdős–Szekeres termination bound
  `(a - 1) * (d - 1) < r.length → IsTerminal a d r` for `Nodup` rows.
- `MisereWin`, `MisereLoss`, `NormalWin`, `NormalLoss`: inductive winning and
  losing predicates, exclusivity (`misere_not_both`, `normal_not_both`), and
  determinacy (`misere_determinacy`, `normal_determinacy`). Deck exhaustion: if no
  unused card remains, `MisereLoss` holds vacuously (the player to move loses), while
  neither `NormalWin` nor `NormalLoss` holds (`NormalLoss` requires an unused card), which
  is why `normal_determinacy` assumes `[Infinite α]`. On `Fin n` with
  `n ≥ (a - 1) * (d - 1) + 1`, `erdos_szekeres_run` rules out exhaustion before a run.
- **Lemma S** (`normal_iff_misere_of_noMinMax`, `normal_iff_misere_nil`): on any nonempty
  linear order with no least and no greatest element (covering both `ℤ` and `ℚ`) and all
  `2 ≤ a`, `2 ≤ d`, the position-level equivalence `normal_iff_misere_of_noMinMax` proves
  that normal play `(a, d)` and misère play `(a - 1, d - 1)` have the exact same winner and
  loser from any duplicate-free row `r` (`r.Nodup`) that is nonterminal for the reduced game
  `(a - 1, d - 1)` (`¬ IsTerminal (a - 1) (d - 1) r`); the empty-row specialization
  `normal_iff_misere_nil` states the equivalence from `[]`.
- **Smallest-card lifting on `ℕ`** (`nat_misere_lift`, adapted from the finite normal-play
  argument in Albert et al. §4.1): if Second Player wins misère `(a, d)` on `ℕ` (with `1 ≤ a`,
  `2 ≤ d`), then First Player wins misère `(a + 1, d)` on `ℕ` by opening with `0`.
- **Hand case `(3, 3)`**: First Player wins misère `(3, 3)` on `ℤ`
  (`misere_3_3_Z_first_wins`), after `[0, 1, -1]` every unused integer terminates
  (`misere_3_3_Z_0_1_neg1_all_term`), whereas `1/2` is safe on `ℚ`
  (`misere_3_3_Q_0_1_neg1_half_safe`).
-/

@[expose] public section

namespace RunGameZ

section GeneralOrder

variable {α : Type*} [LinearOrder α]

/-- `r` contains a strictly increasing subsequence of length `a`. -/
def HasIncRun (a : ℕ) (r : List α) : Prop :=
  ∃ sub : List α, sub.Sublist r ∧ sub.length = a ∧ sub.Pairwise (· < ·)

/-- `r` contains a strictly decreasing subsequence of length `d`. -/
def HasDecRun (d : ℕ) (r : List α) : Prop :=
  ∃ sub : List α, sub.Sublist r ∧ sub.length = d ∧ sub.Pairwise (· > ·)

/-- A row `r` is terminal for parameters `(a, d)` if it has a rising run of length `a`
or a falling run of length `d`. -/
def IsTerminal (a d : ℕ) (r : List α) : Prop :=
  HasIncRun a r ∨ HasDecRun d r

theorem hasIncRun_zero (r : List α) : HasIncRun 0 r :=
  ⟨[], List.nil_sublist r, rfl, List.Pairwise.nil⟩

theorem hasDecRun_zero (r : List α) : HasDecRun 0 r :=
  ⟨[], List.nil_sublist r, rfl, List.Pairwise.nil⟩

theorem not_hasIncRun_nil {a : ℕ} (ha : 1 ≤ a) : ¬ HasIncRun a ([] : List α) := by
  rintro ⟨sub, hsub, hlen, _⟩
  rw [List.sublist_nil.mp hsub] at hlen
  simp at hlen
  omega

theorem not_hasDecRun_nil {d : ℕ} (hd : 1 ≤ d) : ¬ HasDecRun d ([] : List α) := by
  rintro ⟨sub, hsub, hlen, _⟩
  rw [List.sublist_nil.mp hsub] at hlen
  simp at hlen
  omega

theorem not_isTerminal_nil {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) :
    ¬ IsTerminal a d ([] : List α) := by
  rintro (h | h)
  · exact not_hasIncRun_nil ha h
  · exact not_hasDecRun_nil hd h

theorem hasIncRun_mono_len {a₁ a₂ : ℕ} {r : List α} (h : a₁ ≤ a₂) (hrun : HasIncRun a₂ r) :
    HasIncRun a₁ r := by
  rcases hrun with ⟨sub, hsub, hlen, hpw⟩
  refine ⟨sub.take a₁, (List.take_sublist a₁ sub).trans hsub, ?_,
    hpw.sublist (List.take_sublist a₁ sub)⟩
  simp [hlen, h]

theorem hasDecRun_mono_len {d₁ d₂ : ℕ} {r : List α} (h : d₁ ≤ d₂) (hrun : HasDecRun d₂ r) :
    HasDecRun d₁ r := by
  rcases hrun with ⟨sub, hsub, hlen, hpw⟩
  refine ⟨sub.take d₁, (List.take_sublist d₁ sub).trans hsub, ?_,
    hpw.sublist (List.take_sublist d₁ sub)⟩
  simp [hlen, h]

theorem hasIncRun_sublist {a : ℕ} {r₁ r₂ : List α} (h : r₁.Sublist r₂) (hrun : HasIncRun a r₁) :
    HasIncRun a r₂ := by
  rcases hrun with ⟨sub, hsub, hlen, hpw⟩
  exact ⟨sub, hsub.trans h, hlen, hpw⟩

theorem hasDecRun_sublist {d : ℕ} {r₁ r₂ : List α} (h : r₁.Sublist r₂) (hrun : HasDecRun d r₁) :
    HasDecRun d r₂ := by
  rcases hrun with ⟨sub, hsub, hlen, hpw⟩
  exact ⟨sub, hsub.trans h, hlen, hpw⟩

theorem isTerminal_sublist {a d : ℕ} {r₁ r₂ : List α} (h : r₁.Sublist r₂)
    (ht : IsTerminal a d r₁) : IsTerminal a d r₂ :=
  ht.elim (fun h1 => Or.inl (hasIncRun_sublist h h1)) (fun h2 => Or.inr (hasDecRun_sublist h h2))

/-! ### Card Labels `incEnd` and `decEnd` -/

/-- Auxiliary fold-max over a list of naturals. -/
def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem le_listMax {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [listMax, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

theorem listMax_le {xs : List ℕ} {m : ℕ} (h : ∀ x ∈ xs, x ≤ m) : listMax xs ≤ m := by
  induction xs with
  | nil => exact Nat.zero_le m
  | cons y ys ih =>
    simp only [listMax]
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem y hx))

theorem exists_mem_listMax {xs : List ℕ} (hne : xs ≠ []) : listMax xs ∈ xs := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons y ys ih =>
    cases ys with
    | nil => simp [listMax]
    | cons z zs =>
      change max y (listMax (z :: zs)) ∈ y :: z :: zs
      rcases le_total y (listMax (z :: zs)) with hle | hle
      · rw [max_eq_right hle]
        exact List.mem_cons_of_mem y (ih (List.cons_ne_nil z zs))
      · rw [max_eq_left hle]
        exact List.mem_cons_self

/-- Maximum length of a strictly increasing subsequence of `r` whose elements are all `< v`.
Equivalently, the longest rising run in `r` ending at a card `< v`. -/
def incEnd (r : List α) (v : α) : ℕ :=
  listMax ((r.sublists.filter fun s => decide (s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < v)).map List.length)

/-- Maximum length of a strictly decreasing subsequence of `r` whose elements are all `> v`.
Equivalently, the longest falling run in `r` ending at a card `> v`. -/
def decEnd (r : List α) (v : α) : ℕ :=
  listMax ((r.sublists.filter fun s => decide (s.Pairwise (· > ·) ∧ ∀ x ∈ s, v < x)).map List.length)

theorem incEnd_nil (v : α) : incEnd ([] : List α) v = 0 := by
  simp [incEnd, listMax]

theorem decEnd_nil (v : α) : decEnd ([] : List α) v = 0 := by
  simp [decEnd, listMax]

theorem le_incEnd_of_witness {r sub : List α} {v : α}
    (hsub : sub.Sublist r) (hpw : sub.Pairwise (· < ·)) (hlt : ∀ x ∈ sub, x < v) :
    sub.length ≤ incEnd r v := by
  unfold incEnd
  apply le_listMax
  rw [List.mem_map]
  refine ⟨sub, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨List.mem_sublists.mpr hsub, decide_eq_true ⟨hpw, hlt⟩⟩

theorem le_decEnd_of_witness {r sub : List α} {v : α}
    (hsub : sub.Sublist r) (hpw : sub.Pairwise (· > ·)) (hgt : ∀ x ∈ sub, v < x) :
    sub.length ≤ decEnd r v := by
  unfold decEnd
  apply le_listMax
  rw [List.mem_map]
  refine ⟨sub, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨List.mem_sublists.mpr hsub, decide_eq_true ⟨hpw, hgt⟩⟩

theorem exists_incEnd_witness (r : List α) (v : α) :
    ∃ sub : List α, sub.Sublist r ∧ sub.length = incEnd r v ∧
      sub.Pairwise (· < ·) ∧ ∀ x ∈ sub, x < v := by
  have hnil : ([] : List α) ∈
      r.sublists.filter (fun s => decide (s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < v)) := by
    rw [List.mem_filter]
    exact ⟨List.mem_sublists.mpr (List.nil_sublist r), decide_eq_true ⟨List.Pairwise.nil, by simp⟩⟩
  have hne : ((r.sublists.filter fun s =>
      decide (s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < v)).map List.length) ≠ [] := by
    intro h
    have := List.mem_map_of_mem (f := List.length) hnil
    rw [h] at this
    simp at this
  have hmem := exists_mem_listMax hne
  rw [List.mem_map] at hmem
  rcases hmem with ⟨sub, hsub, hlen⟩
  rw [List.mem_filter] at hsub
  rcases hsub with ⟨hsub1, hsub2⟩
  rw [decide_eq_true_eq] at hsub2
  exact ⟨sub, List.mem_sublists.mp hsub1, hlen, hsub2.1, hsub2.2⟩

theorem exists_decEnd_witness (r : List α) (v : α) :
    ∃ sub : List α, sub.Sublist r ∧ sub.length = decEnd r v ∧
      sub.Pairwise (· > ·) ∧ ∀ x ∈ sub, v < x := by
  have hnil : ([] : List α) ∈
      r.sublists.filter (fun s => decide (s.Pairwise (· > ·) ∧ ∀ x ∈ s, v < x)) := by
    rw [List.mem_filter]
    exact ⟨List.mem_sublists.mpr (List.nil_sublist r), decide_eq_true ⟨List.Pairwise.nil, by simp⟩⟩
  have hne : ((r.sublists.filter fun s =>
      decide (s.Pairwise (· > ·) ∧ ∀ x ∈ s, v < x)).map List.length) ≠ [] := by
    intro h
    have := List.mem_map_of_mem (f := List.length) hnil
    rw [h] at this
    simp at this
  have hmem := exists_mem_listMax hne
  rw [List.mem_map] at hmem
  rcases hmem with ⟨sub, hsub, hlen⟩
  rw [List.mem_filter] at hsub
  rcases hsub with ⟨hsub1, hsub2⟩
  rw [decide_eq_true_eq] at hsub2
  exact ⟨sub, List.mem_sublists.mp hsub1, hlen, hsub2.1, hsub2.2⟩

theorem incEnd_mono_card {r : List α} {u v : α} (h : u ≤ v) : incEnd r u ≤ incEnd r v := by
  rcases exists_incEnd_witness r u with ⟨sub, hsub, hlen, hpw, hlt⟩
  rw [← hlen]
  exact le_incEnd_of_witness hsub hpw (fun x hx => lt_of_lt_of_le (hlt x hx) h)

theorem decEnd_anti_card {r : List α} {u v : α} (h : u ≤ v) : decEnd r v ≤ decEnd r u := by
  rcases exists_decEnd_witness r v with ⟨sub, hsub, hlen, hpw, hgt⟩
  rw [← hlen]
  exact le_decEnd_of_witness hsub hpw (fun x hx => lt_of_le_of_lt h (hgt x hx))

omit [LinearOrder α] in
theorem sublist_append_singleton_cases {r sub : List α} {w : α} (h : sub.Sublist (r ++ [w])) :
    sub.Sublist r ∨ ∃ sub', sub'.Sublist r ∧ sub = sub' ++ [w] := by
  rw [List.sublist_append_iff] at h
  rcases h with ⟨l₁, l₂, rfl, h₁, h₂⟩
  cases h₂ with
  | cons _ h₃ =>
    rw [List.sublist_nil.mp h₃]
    exact Or.inl (by simpa using h₁)
  | cons_cons _ h₃ =>
    rw [List.sublist_nil.mp h₃]
    exact Or.inr ⟨l₁, h₁, rfl⟩

/-- Exact update law for `incEnd` on appending `w` to `r`. -/
theorem incEnd_append_singleton (r : List α) (w v : α) :
    incEnd (r ++ [w]) v = if w < v then max (incEnd r v) (incEnd r w + 1) else incEnd r v := by
  split_ifs with hwv
  · apply le_antisymm
    · rcases exists_incEnd_witness (r ++ [w]) v with ⟨sub, hsub, hlen, hpw, hlt⟩
      rw [← hlen]
      rcases sublist_append_singleton_cases hsub with hsub_r | ⟨sub', hsub', rfl⟩
      · exact le_trans (le_incEnd_of_witness hsub_r hpw hlt) (le_max_left _ _)
      · rw [List.pairwise_append] at hpw
        have hlt_w : ∀ x ∈ sub', x < w := fun x hx => hpw.2.2 x hx w List.mem_cons_self
        have hlen' : sub'.length ≤ incEnd r w := le_incEnd_of_witness hsub' hpw.1 hlt_w
        simp only [List.length_append, List.length_singleton]
        exact le_trans (Nat.add_le_add_right hlen' 1) (le_max_right _ _)
    · apply max_le
      · rcases exists_incEnd_witness r v with ⟨sub, hsub, hlen, hpw, hlt⟩
        rw [← hlen]
        exact le_incEnd_of_witness (hsub.trans (List.sublist_append_left r [w])) hpw hlt
      · rcases exists_incEnd_witness r w with ⟨sub, hsub, hlen, hpw, hlt⟩
        have hsub' : (sub ++ [w]).Sublist (r ++ [w]) := hsub.append (List.Sublist.refl [w])
        have hpw' : (sub ++ [w]).Pairwise (· < ·) := by
          rw [List.pairwise_append]
          exact ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact hlt x hx⟩
        have hlt' : ∀ x ∈ sub ++ [w], x < v := by
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact lt_trans (hlt x hx) hwv
          · exact hwv
        have hle := le_incEnd_of_witness hsub' hpw' hlt'
        simpa [hlen] using hle
  · apply le_antisymm
    · rcases exists_incEnd_witness (r ++ [w]) v with ⟨sub, hsub, hlen, hpw, hlt⟩
      rw [← hlen]
      rcases sublist_append_singleton_cases hsub with hsub_r | ⟨sub', _, rfl⟩
      · exact le_incEnd_of_witness hsub_r hpw hlt
      · exact absurd (hlt w (by simp)) hwv
    · rcases exists_incEnd_witness r v with ⟨sub, hsub, hlen, hpw, hlt⟩
      rw [← hlen]
      exact le_incEnd_of_witness (hsub.trans (List.sublist_append_left r [w])) hpw hlt

/-- Exact update law for `decEnd` on appending `w` to `r`. -/
theorem decEnd_append_singleton (r : List α) (w v : α) :
    decEnd (r ++ [w]) v = if v < w then max (decEnd r v) (decEnd r w + 1) else decEnd r v := by
  split_ifs with hvw
  · apply le_antisymm
    · rcases exists_decEnd_witness (r ++ [w]) v with ⟨sub, hsub, hlen, hpw, hgt⟩
      rw [← hlen]
      rcases sublist_append_singleton_cases hsub with hsub_r | ⟨sub', hsub', rfl⟩
      · exact le_trans (le_decEnd_of_witness hsub_r hpw hgt) (le_max_left _ _)
      · rw [List.pairwise_append] at hpw
        have hgt_w : ∀ x ∈ sub', w < x := fun x hx => hpw.2.2 x hx w List.mem_cons_self
        have hlen' : sub'.length ≤ decEnd r w := le_decEnd_of_witness hsub' hpw.1 hgt_w
        simp only [List.length_append, List.length_singleton]
        exact le_trans (Nat.add_le_add_right hlen' 1) (le_max_right _ _)
    · apply max_le
      · rcases exists_decEnd_witness r v with ⟨sub, hsub, hlen, hpw, hgt⟩
        rw [← hlen]
        exact le_decEnd_of_witness (hsub.trans (List.sublist_append_left r [w])) hpw hgt
      · rcases exists_decEnd_witness r w with ⟨sub, hsub, hlen, hpw, hgt⟩
        have hsub' : (sub ++ [w]).Sublist (r ++ [w]) := hsub.append (List.Sublist.refl [w])
        have hpw' : (sub ++ [w]).Pairwise (· > ·) := by
          rw [List.pairwise_append]
          exact ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact hgt x hx⟩
        have hgt' : ∀ x ∈ sub ++ [w], v < x := by
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact lt_trans hvw (hgt x hx)
          · exact hvw
        have hle := le_decEnd_of_witness hsub' hpw' hgt'
        simpa [hlen] using hle
  · apply le_antisymm
    · rcases exists_decEnd_witness (r ++ [w]) v with ⟨sub, hsub, hlen, hpw, hgt⟩
      rw [← hlen]
      rcases sublist_append_singleton_cases hsub with hsub_r | ⟨sub', _, rfl⟩
      · exact le_decEnd_of_witness hsub_r hpw hgt
      · exact absurd (hgt w (by simp)) hvw
    · rcases exists_decEnd_witness r v with ⟨sub, hsub, hlen, hpw, hgt⟩
      rw [← hlen]
      exact le_decEnd_of_witness (hsub.trans (List.sublist_append_left r [w])) hpw hgt

theorem hasIncRun_append_singleton_iff (a : ℕ) (r : List α) (v : α) :
    HasIncRun a (r ++ [v]) ↔ HasIncRun a r ∨ a ≤ incEnd r v + 1 := by
  constructor
  · rintro ⟨sub, hsub, hlen, hpw⟩
    rcases sublist_append_singleton_cases hsub with hsub_r | ⟨sub', hsub', rfl⟩
    · exact Or.inl ⟨sub, hsub_r, hlen, hpw⟩
    · right
      rw [List.pairwise_append] at hpw
      have hlt : ∀ x ∈ sub', x < v := fun x hx => hpw.2.2 x hx v List.mem_cons_self
      have hle := le_incEnd_of_witness hsub' hpw.1 hlt
      simp only [List.length_append, List.length_singleton] at hlen
      omega
  · rintro (h | h)
    · exact hasIncRun_sublist (List.sublist_append_left r [v]) h
    · rcases exists_incEnd_witness r v with ⟨sub, hsub, hlen, hpw, hlt⟩
      have hrun : HasIncRun (incEnd r v + 1) (r ++ [v]) := by
        refine ⟨sub ++ [v], hsub.append (List.Sublist.refl [v]), by simp [hlen], ?_⟩
        rw [List.pairwise_append]
        exact ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact hlt x hx⟩
      exact hasIncRun_mono_len h hrun

theorem hasDecRun_append_singleton_iff (d : ℕ) (r : List α) (v : α) :
    HasDecRun d (r ++ [v]) ↔ HasDecRun d r ∨ d ≤ decEnd r v + 1 := by
  constructor
  · rintro ⟨sub, hsub, hlen, hpw⟩
    rcases sublist_append_singleton_cases hsub with hsub_r | ⟨sub', hsub', rfl⟩
    · exact Or.inl ⟨sub, hsub_r, hlen, hpw⟩
    · right
      rw [List.pairwise_append] at hpw
      have hgt : ∀ x ∈ sub', v < x := fun x hx => hpw.2.2 x hx v List.mem_cons_self
      have hle := le_decEnd_of_witness hsub' hpw.1 hgt
      simp only [List.length_append, List.length_singleton] at hlen
      omega
  · rintro (h | h)
    · exact hasDecRun_sublist (List.sublist_append_left r [v]) h
    · rcases exists_decEnd_witness r v with ⟨sub, hsub, hlen, hpw, hgt⟩
      have hrun : HasDecRun (decEnd r v + 1) (r ++ [v]) := by
        refine ⟨sub ++ [v], hsub.append (List.Sublist.refl [v]), by simp [hlen], ?_⟩
        rw [List.pairwise_append]
        exact ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact hgt x hx⟩
      exact hasDecRun_mono_len h hrun

/-- Exact terminal criterion on appending a card `v` to a non-terminal row `r`. -/
theorem isTerminal_append_singleton_iff {a d : ℕ} {r : List α} (hnt : ¬ IsTerminal a d r) (v : α) :
    IsTerminal a d (r ++ [v]) ↔ a ≤ incEnd r v + 1 ∨ d ≤ decEnd r v + 1 := by
  have h1 : ¬ HasIncRun a r := fun h => hnt (Or.inl h)
  have h2 : ¬ HasDecRun d r := fun h => hnt (Or.inr h)
  simp only [IsTerminal, hasIncRun_append_singleton_iff, hasDecRun_append_singleton_iff, h1, h2,
    false_or]

/-! ### Erdős–Szekeres Termination Theorem -/

/-- **Erdős–Szekeres Theorem for distinct rows** (`1 ≤ a`, `1 ≤ d`): any `Nodup` list of length
strictly greater than `(a - 1) * (d - 1)` contains a strictly increasing subsequence of length `a`
or a strictly decreasing subsequence of length `d`. -/
theorem erdos_szekeres_run {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {r : List α}
    (hnodup : r.Nodup) (hlen : (a - 1) * (d - 1) < r.length) :
    IsTerminal a d r := by
  by_contra hnt
  have hni : ¬ HasIncRun a r := fun h => hnt (Or.inl h)
  have hnd : ¬ HasDecRun d r := fun h => hnt (Or.inr h)
  have hlt_a : ∀ i : Fin r.length, incEnd (r.take i.1) r[i] < a - 1 := by
    intro i
    have htake : r.take i.1 ++ [r[i]] = r.take (i.1 + 1) :=
      (List.take_succ_eq_append_getElem i.2).symm
    have hsub : (r.take i.1 ++ [r[i]]).Sublist r := by
      rw [htake]; exact List.take_sublist _ r
    by_contra hge
    have hge' : a ≤ incEnd (r.take i.1) r[i] + 1 := by omega
    have hrun : HasIncRun a (r.take i.1 ++ [r[i]]) :=
      (hasIncRun_append_singleton_iff a (r.take i.1) r[i]).mpr (Or.inr hge')
    exact hni (hasIncRun_sublist hsub hrun)
  have hlt_d : ∀ i : Fin r.length, decEnd (r.take i.1) r[i] < d - 1 := by
    intro i
    have htake : r.take i.1 ++ [r[i]] = r.take (i.1 + 1) :=
      (List.take_succ_eq_append_getElem i.2).symm
    have hsub : (r.take i.1 ++ [r[i]]).Sublist r := by
      rw [htake]; exact List.take_sublist _ r
    by_contra hge
    have hge' : d ≤ decEnd (r.take i.1) r[i] + 1 := by omega
    have hrun : HasDecRun d (r.take i.1 ++ [r[i]]) :=
      (hasDecRun_append_singleton_iff d (r.take i.1) r[i]).mpr (Or.inr hge')
    exact hnd (hasDecRun_sublist hsub hrun)
  let φ : Fin r.length → Fin (a - 1) × Fin (d - 1) :=
    fun i => (⟨incEnd (r.take i.1) r[i], hlt_a i⟩, ⟨decEnd (r.take i.1) r[i], hlt_d i⟩)
  have hne_lt : ∀ i j : Fin r.length, i.1 < j.1 → φ i ≠ φ j := by
    intro i j hlt hij
    have hval_ne : r[i] ≠ r[j] := by
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hnodup) heq
      omega
    have htake_sub : (r.take i.1 ++ [r[i]]).Sublist (r.take j.1) := by
      have h1 : r.take i.1 ++ [r[i]] = r.take (i.1 + 1) :=
        (List.take_succ_eq_append_getElem i.2).symm
      rw [h1]
      have h2 : (r.take j.1).take (i.1 + 1) = r.take (i.1 + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [← h2]
      exact List.take_sublist _ _
    rcases lt_or_gt_of_ne hval_ne with hlt_v | hgt_v
    · rcases exists_incEnd_witness (r.take i.1) r[i] with ⟨sub, hsub, hsublen, hpw, hsublt⟩
      have hsub' : (sub ++ [r[i]]).Sublist (r.take j.1) :=
        (hsub.append (List.Sublist.refl [r[i]])).trans htake_sub
      have hpw' : (sub ++ [r[i]]).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        exact ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact hsublt x hx⟩
      have hlt' : ∀ x ∈ sub ++ [r[i]], x < r[j] := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact lt_trans (hsublt x hx) hlt_v
        · exact hlt_v
      have hle := le_incEnd_of_witness hsub' hpw' hlt'
      have hfst : incEnd (r.take i.1) r[i] = incEnd (r.take j.1) r[j] := by
        have := congrArg (fun p => p.1.1) hij
        simpa [φ] using this
      simp only [List.length_append, List.length_singleton, hsublen] at hle
      omega
    · rcases exists_decEnd_witness (r.take i.1) r[i] with ⟨sub, hsub, hsublen, hpw, hsubgt⟩
      have hsub' : (sub ++ [r[i]]).Sublist (r.take j.1) :=
        (hsub.append (List.Sublist.refl [r[i]])).trans htake_sub
      have hpw' : (sub ++ [r[i]]).Pairwise (· > ·) := by
        rw [List.pairwise_append]
        exact ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact hsubgt x hx⟩
      have hgt' : ∀ x ∈ sub ++ [r[i]], r[j] < x := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact lt_trans hgt_v (hsubgt x hx)
        · exact hgt_v
      have hle := le_decEnd_of_witness hsub' hpw' hgt'
      have hsnd : decEnd (r.take i.1) r[i] = decEnd (r.take j.1) r[j] := by
        have := congrArg (fun p => p.2.1) hij
        simpa [φ] using this
      simp only [List.length_append, List.length_singleton, hsublen] at hle
      omega
  have hinj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hne_lt i j hlt hij
    · exact hne_lt j i hgt hij.symm
  have hcard := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  omega

/-! ### Misère and Normal Play Winning / Losing Predicates -/

mutual
  /-- Player-to-move has a winning strategy in misère `(a, d)` from row `r`:
  there is a safe unused card `x ∉ r` leaving the opponent in a losing position. -/
  inductive MisereWin (a d : ℕ) : List α → Prop where
    | mk {r : List α} (x : α) (hx : x ∉ r) (hnt : ¬ IsTerminal a d (r ++ [x]))
        (hloss : MisereLoss a d (r ++ [x])) : MisereWin a d r

  /-- Player-to-move loses in misère `(a, d)` from row `r`:
  every non-terminating unused card `x ∉ r` hands the opponent a winning position. -/
  inductive MisereLoss (a d : ℕ) : List α → Prop where
    | mk {r : List α}
        (h : ∀ x : α, x ∉ r → ¬ IsTerminal a d (r ++ [x]) → MisereWin a d (r ++ [x])) :
        MisereLoss a d r
end

/-- No position is simultaneously a misère win and a misère loss. -/
theorem misere_not_both {a d : ℕ} {r : List α} :
    ¬ (MisereWin a d r ∧ MisereLoss a d r) := by
  rintro ⟨hw, hl⟩
  exact @MisereWin.rec α _ a d
    (motive_1 := fun r _ => ¬ MisereLoss a d r)
    (motive_2 := fun r _ => ¬ MisereWin a d r)
    (fun x hx hnt _ ih hl => by
      cases hl with
      | mk hall => exact ih (hall x hx hnt))
    (fun _ ih hw => by
      cases hw with
      | mk x hx hnt hloss => exact ih x hx hnt hloss)
    r hw hl

theorem not_misereWin_of_misereLoss {a d : ℕ} {r : List α} (hl : MisereLoss a d r) :
    ¬ MisereWin a d r :=
  fun hw => misere_not_both ⟨hw, hl⟩

/-- **Misère determinacy** (`1 ≤ a`, `1 ≤ d`): every `Nodup` position is either a misère win or a misère loss. -/
theorem misere_determinacy {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {r : List α}
    (hnodup : r.Nodup) : MisereWin a d r ∨ MisereLoss a d r := by
  suffices ∀ n : ℕ, ∀ r : List α, r.Nodup → (a - 1) * (d - 1) + 1 - r.length ≤ n →
      MisereWin a d r ∨ MisereLoss a d r by
    exact this ((a - 1) * (d - 1) + 1 - r.length) r hnodup le_rfl
  intro n
  induction n with
  | zero =>
    intro r hnodup hlen
    right
    refine MisereLoss.mk (fun x hx hnt => ?_)
    have hnodup' : (r ++ [x]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnodup, List.nodup_singleton x, fun y hy z hz => by
        simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx (h ▸ hy)⟩
    exact absurd (erdos_szekeres_run ha hd hnodup' (by simp; omega)) hnt
  | succ n ih =>
    intro r hnodup hlen
    by_cases hwin : ∃ x : α, x ∉ r ∧ ¬ IsTerminal a d (r ++ [x]) ∧ MisereLoss a d (r ++ [x])
    · rcases hwin with ⟨x, hx, hnt, hloss⟩
      exact Or.inl (MisereWin.mk x hx hnt hloss)
    · right
      refine MisereLoss.mk (fun x hx hnt => ?_)
      have hnodup' : (r ++ [x]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnodup, List.nodup_singleton x, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx (h ▸ hy)⟩
      have hlen' : (r ++ [x]).length ≤ (a - 1) * (d - 1) := by
        by_contra hgt
        exact hnt (erdos_szekeres_run ha hd hnodup' (by omega))
      have hfuel : (a - 1) * (d - 1) + 1 - (r ++ [x]).length ≤ n := by
        simp only [List.length_append, List.length_singleton] at hlen' ⊢
        omega
      rcases ih (r ++ [x]) hnodup' hfuel with hw | hl
      · exact hw
      · exact absurd ⟨x, hx, hnt, hl⟩ hwin

theorem misereLoss_iff_not_misereWin {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {r : List α}
    (hnodup : r.Nodup) : MisereLoss a d r ↔ ¬ MisereWin a d r :=
  ⟨not_misereWin_of_misereLoss, fun hnw => (misere_determinacy ha hd hnodup).resolve_left hnw⟩

mutual
  /-- Player-to-move has a winning strategy in normal `(a, d)` from row `r`:
  there is an unused card `x ∉ r` that either completes a terminal run (winning immediately)
  or leaves the opponent in a losing position. -/
  inductive NormalWin (a d : ℕ) : List α → Prop where
    | term {r : List α} (x : α) (hx : x ∉ r) (ht : IsTerminal a d (r ++ [x])) :
        NormalWin a d r
    | step {r : List α} (x : α) (hx : x ∉ r) (hnt : ¬ IsTerminal a d (r ++ [x]))
        (hloss : NormalLoss a d (r ++ [x])) : NormalWin a d r

  /-- Player-to-move loses in normal `(a, d)` from row `r`:
  at least one unused card exists, and every unused card fails to terminate
  and hands the opponent a winning position. -/
  inductive NormalLoss (a d : ℕ) : List α → Prop where
    | mk {r : List α} (hne : ∃ x : α, x ∉ r)
        (hnt : ∀ x : α, x ∉ r → ¬ IsTerminal a d (r ++ [x]))
        (hwin : ∀ x : α, x ∉ r → NormalWin a d (r ++ [x])) :
        NormalLoss a d r
end

/-- No position is simultaneously a normal win and a normal loss. -/
theorem normal_not_both {a d : ℕ} {r : List α} :
    ¬ (NormalWin a d r ∧ NormalLoss a d r) := by
  rintro ⟨hw, hl⟩
  exact @NormalWin.rec α _ a d
    (motive_1 := fun r _ => ¬ NormalLoss a d r)
    (motive_2 := fun r _ => ¬ NormalWin a d r)
    (fun x hx ht hl => by
      cases hl with
      | mk _ hnt _ => exact hnt x hx ht)
    (fun x hx _ _ ih hl => by
      cases hl with
      | mk _ _ hwin => exact ih (hwin x hx))
    (fun _ hnt _ ih hw => by
      cases hw with
      | term x hx ht => exact hnt x hx ht
      | step x hx _ hloss => exact ih x hx hloss)
    r hw hl

theorem not_normalWin_of_normalLoss {a d : ℕ} {r : List α} (hl : NormalLoss a d r) :
    ¬ NormalWin a d r :=
  fun hw => normal_not_both ⟨hw, hl⟩

/-- **Normal determinacy** (`1 ≤ a`, `1 ≤ d`) on any infinite linear order: every `Nodup`
position is either a normal win or a normal loss. -/
theorem normal_determinacy [Infinite α] {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {r : List α}
    (hnodup : r.Nodup) : NormalWin a d r ∨ NormalLoss a d r := by
  suffices ∀ n : ℕ, ∀ r : List α, r.Nodup → (a - 1) * (d - 1) + 1 - r.length ≤ n →
      NormalWin a d r ∨ NormalLoss a d r by
    exact this ((a - 1) * (d - 1) + 1 - r.length) r hnodup le_rfl
  intro n
  induction n with
  | zero =>
    intro r hnodup hlen
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset r.toFinset
    have hx' : x ∉ r := by simpa using hx
    left
    have hnodup' : (r ++ [x]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnodup, List.nodup_singleton x, fun y hy z hz => by
        simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx' (h ▸ hy)⟩
    exact NormalWin.term x hx' (erdos_szekeres_run ha hd hnodup' (by simp; omega))
  | succ n ih =>
    intro r hnodup hlen
    by_cases hterm : ∃ x : α, x ∉ r ∧ IsTerminal a d (r ++ [x])
    · rcases hterm with ⟨x, hx, ht⟩
      exact Or.inl (NormalWin.term x hx ht)
    · by_cases hstep : ∃ x : α, x ∉ r ∧ ¬ IsTerminal a d (r ++ [x]) ∧ NormalLoss a d (r ++ [x])
      · rcases hstep with ⟨x, hx, hnt, hloss⟩
        exact Or.inl (NormalWin.step x hx hnt hloss)
      · right
        obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset r.toFinset
        refine NormalLoss.mk ⟨x₀, by simpa using hx₀⟩
          (fun x hx ht => hterm ⟨x, hx, ht⟩) (fun x hx => ?_)
        have hnt : ¬ IsTerminal a d (r ++ [x]) := fun ht => hterm ⟨x, hx, ht⟩
        have hnodup' : (r ++ [x]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnodup, List.nodup_singleton x, fun y hy z hz => by
            simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx (h ▸ hy)⟩
        have hlen' : (r ++ [x]).length ≤ (a - 1) * (d - 1) := by
          by_contra hgt
          exact hnt (erdos_szekeres_run ha hd hnodup' (by omega))
        have hfuel : (a - 1) * (d - 1) + 1 - (r ++ [x]).length ≤ n := by
          simp only [List.length_append, List.length_singleton] at hlen' ⊢
          omega
        rcases ih (r ++ [x]) hnodup' hfuel with hw | hl
        · exact hw
        · exact absurd ⟨x, hx, hnt, hl⟩ hstep

theorem normalLoss_iff_not_normalWin [Infinite α] {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    {r : List α} (hnodup : r.Nodup) : NormalLoss a d r ↔ ¬ NormalWin a d r :=
  ⟨not_normalWin_of_normalLoss, fun hnw => (normal_determinacy ha hd hnodup).resolve_left hnw⟩

/-! ### Lemma S: Normal `(a, d)` ↔ Misère `(a - 1, d - 1)` with No Min/Max -/

theorem exists_gt_all [Nonempty α] [NoMaxOrder α] (s : List α) :
    ∃ y : α, ∀ w ∈ s, w < y := by
  induction s with
  | nil =>
    obtain ⟨y⟩ := ‹Nonempty α›
    exact ⟨y, by simp⟩
  | cons a t ih =>
    rcases ih with ⟨y, hy⟩
    obtain ⟨z, hz⟩ := exists_gt (max a y)
    refine ⟨z, fun w hw => ?_⟩
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact lt_of_le_of_lt (le_max_left _ _) hz
    · exact lt_trans (hy w hw) (lt_of_le_of_lt (le_max_right _ _) hz)

theorem exists_lt_all [Nonempty α] [NoMinOrder α] (s : List α) :
    ∃ y : α, ∀ w ∈ s, y < w := by
  induction s with
  | nil =>
    obtain ⟨y⟩ := ‹Nonempty α›
    exact ⟨y, by simp⟩
  | cons a t ih =>
    rcases ih with ⟨y, hy⟩
    obtain ⟨z, hz⟩ := exists_lt (min a y)
    refine ⟨z, fun w hw => ?_⟩
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact lt_of_lt_of_le hz (min_le_left _ _)
    · exact lt_trans (lt_of_lt_of_le hz (min_le_right _ _)) (hy w hw)

theorem noMinMax_exists_term_of_pred_term [Nonempty α] [NoMinOrder α] [NoMaxOrder α]
    {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) {s : List α} (ht : IsTerminal (a - 1) (d - 1) s) :
    ∃ y : α, y ∉ s ∧ IsTerminal a d (s ++ [y]) := by
  rcases ht with ⟨sub, hsub, hlen, hpw⟩ | ⟨sub, hsub, hlen, hpw⟩
  · obtain ⟨y, hy⟩ := exists_gt_all s
    refine ⟨y, fun hmem => lt_irrefl y (hy y hmem), Or.inl ?_⟩
    refine ⟨sub ++ [y], hsub.append (List.Sublist.refl [y]), by simp [hlen]; omega, ?_⟩
    rw [List.pairwise_append]
    exact ⟨hpw, List.pairwise_singleton _ _, fun x hx z hz => by
      simp only [List.mem_singleton] at hz; subst hz
      exact hy x (hsub.subset hx)⟩
  · obtain ⟨y, hy⟩ := exists_lt_all s
    refine ⟨y, fun hmem => lt_irrefl y (hy y hmem), Or.inr ?_⟩
    refine ⟨sub ++ [y], hsub.append (List.Sublist.refl [y]), by simp [hlen]; omega, ?_⟩
    rw [List.pairwise_append]
    exact ⟨hpw, List.pairwise_singleton _ _, fun x hx z hz => by
      simp only [List.mem_singleton] at hz; subst hz
      exact hy x (hsub.subset hx)⟩

theorem not_terminal_of_not_pred_terminal_append {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d)
    {r : List α} (hnt : ¬ IsTerminal (a - 1) (d - 1) r) (x : α) :
    ¬ IsTerminal a d (r ++ [x]) := by
  rintro (⟨sub, hsub, hlen, hpw⟩ | ⟨sub, hsub, hlen, hpw⟩)
  · rcases sublist_append_singleton_cases hsub with hsub_r | ⟨sub', hsub', rfl⟩
    · exact hnt (Or.inl (hasIncRun_mono_len (by omega) ⟨sub, hsub_r, hlen, hpw⟩))
    · rw [List.pairwise_append] at hpw
      simp only [List.length_append, List.length_singleton] at hlen
      exact hnt (Or.inl ⟨sub', hsub', by omega, hpw.1⟩)
  · rcases sublist_append_singleton_cases hsub with hsub_r | ⟨sub', hsub', rfl⟩
    · exact hnt (Or.inr (hasDecRun_mono_len (by omega) ⟨sub, hsub_r, hlen, hpw⟩))
    · rw [List.pairwise_append] at hpw
      simp only [List.length_append, List.length_singleton] at hlen
      exact hnt (Or.inr ⟨sub', hsub', by omega, hpw.1⟩)

/-- **Lemma S** (Albert et al. 2009, remark after Proposition 7): on any nonempty linear order
without a least or greatest element (including both `ℤ` and `ℚ`), for `2 ≤ a`, `2 ≤ d`, and
any non-terminal `Nodup` row `r` for `(a - 1, d - 1)`, normal `(a, d)` and misère `(a - 1, d - 1)`
have the exact same winner and loser. -/
theorem normal_iff_misere_of_noMinMax [Nonempty α] [NoMinOrder α] [NoMaxOrder α]
    {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) {r : List α}
    (hnodup : r.Nodup) (hnt : ¬ IsTerminal (a - 1) (d - 1) r) :
    (NormalWin a d r ↔ MisereWin (a - 1) (d - 1) r) ∧
    (NormalLoss a d r ↔ MisereLoss (a - 1) (d - 1) r) := by
  suffices ∀ n : ℕ, ∀ r : List α, r.Nodup → ¬ IsTerminal (a - 1) (d - 1) r →
      (a - 2) * (d - 2) + 1 - r.length ≤ n →
      (NormalWin a d r ↔ MisereWin (a - 1) (d - 1) r) ∧
      (NormalLoss a d r ↔ MisereLoss (a - 1) (d - 1) r) by
    exact this ((a - 2) * (d - 2) + 1 - r.length) r hnodup hnt le_rfl
  intro n
  induction n with
  | zero =>
    intro r hnodup hnt hlen
    have hgt : ((a - 1) - 1) * ((d - 1) - 1) < r.length := by
      have h1 : a - 1 - 1 = a - 2 := by omega
      have h2 : d - 1 - 1 = d - 2 := by omega
      rw [h1, h2]
      omega
    exact absurd (erdos_szekeres_run (by omega) (by omega) hnodup hgt) hnt
  | succ n ih =>
    intro r hnodup hnt hlen
    have hstep_ih : ∀ x : α, x ∉ r → ¬ IsTerminal (a - 1) (d - 1) (r ++ [x]) →
        (NormalWin a d (r ++ [x]) ↔ MisereWin (a - 1) (d - 1) (r ++ [x])) ∧
        (NormalLoss a d (r ++ [x]) ↔ MisereLoss (a - 1) (d - 1) (r ++ [x])) := by
      intro x hx hnt'
      have hnodup' : (r ++ [x]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnodup, List.nodup_singleton x, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx (h ▸ hy)⟩
      have hlen' : (r ++ [x]).length ≤ (a - 2) * (d - 2) := by
        by_contra hgt
        have hgt' : ((a - 1) - 1) * ((d - 1) - 1) < (r ++ [x]).length := by
          have h1 : a - 1 - 1 = a - 2 := by omega
          have h2 : d - 1 - 1 = d - 2 := by omega
          rw [h1, h2]; omega
        exact hnt' (erdos_szekeres_run (by omega) (by omega) hnodup' hgt')
      have hfuel : (a - 2) * (d - 2) + 1 - (r ++ [x]).length ≤ n := by
        simp only [List.length_append, List.length_singleton] at hlen' ⊢
        omega
      exact ih (r ++ [x]) hnodup' hnt' hfuel
    constructor
    · constructor
      · intro hnw
        cases hnw with
        | term x hx ht =>
          exact absurd ht (not_terminal_of_not_pred_terminal_append ha hd hnt x)
        | step x hx _ hloss =>
          have hnt' : ¬ IsTerminal (a - 1) (d - 1) (r ++ [x]) := by
            intro ht'
            obtain ⟨y, hy, hty⟩ := noMinMax_exists_term_of_pred_term ha hd ht'
            cases hloss with
            | mk _ hnt_y _ => exact hnt_y y hy hty
          exact MisereWin.mk x hx hnt' ((hstep_ih x hx hnt').2.mp hloss)
      · intro hmw
        cases hmw with
        | mk x hx hnt' hloss =>
          exact NormalWin.step x hx
            (not_terminal_of_not_pred_terminal_append ha hd hnt x)
            ((hstep_ih x hx hnt').2.mpr hloss)
    · constructor
      · intro hnl
        cases hnl with
        | mk _ _ hwin =>
          refine MisereLoss.mk (fun x hx hnt' => ?_)
          exact (hstep_ih x hx hnt').1.mp (hwin x hx)
      · intro hml
        cases hml with
        | mk hall =>
          obtain ⟨y₀, hy₀⟩ := exists_gt_all r
          refine NormalLoss.mk ⟨y₀, fun h => lt_irrefl y₀ (hy₀ y₀ h)⟩
            (fun x _ => not_terminal_of_not_pred_terminal_append ha hd hnt x)
            (fun x hx => ?_)
          by_cases ht' : IsTerminal (a - 1) (d - 1) (r ++ [x])
          · obtain ⟨y, hy, hty⟩ := noMinMax_exists_term_of_pred_term ha hd ht'
            exact NormalWin.term y hy hty
          · exact (hstep_ih x hx ht').1.mpr (hall x hx ht')

/-- Empty-row specialization of Lemma S: on any `[LinearOrder α] [Nonempty α] [NoMinOrder α]
[NoMaxOrder α]` with `2 ≤ a` and `2 ≤ d`, normal `(a, d)` and misère `(a - 1, d - 1)` agree
from the empty row `[]`. -/
theorem normal_iff_misere_nil [Nonempty α] [NoMinOrder α] [NoMaxOrder α]
    {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) :
    (NormalWin a d ([] : List α) ↔ MisereWin (a - 1) (d - 1) ([] : List α)) ∧
    (NormalLoss a d ([] : List α) ↔ MisereLoss (a - 1) (d - 1) ([] : List α)) :=
  normal_iff_misere_of_noMinMax ha hd List.nodup_nil
    (not_isTerminal_nil (by omega) (by omega))

end GeneralOrder

/-! ### Smallest-Card Lifting on `ℕ` (adapted from finite normal play, Albert et al. §4.1) -/

section NatLift

theorem hasIncRun_zero_cons_shift {a : ℕ} (s : List ℕ) :
    HasIncRun (a + 1) (0 :: s.map (· + 1)) ↔ HasIncRun a s := by
  constructor
  · rintro ⟨sub, hsub, hlen, hpw⟩
    cases hsub with
    | cons _ hsub' =>
      have hlen' : (sub.take a).length = a := by simp [hlen]
      have hpw' : (sub.take a).Pairwise (· < ·) := hpw.sublist (List.take_sublist a sub)
      have hsub'' : (sub.take a).Sublist (s.map (· + 1)) :=
        (List.take_sublist a sub).trans hsub'
      refine ⟨(sub.take a).map (· - 1), ?_, by simp [hlen], ?_⟩
      · have hm := hsub''.map (· - 1)
        simpa [List.map_map, Function.comp_def] using hm
      · rw [List.pairwise_map]
        refine hpw'.imp_of_mem (fun {x y} hx hy hxy => ?_)
        have hx' : 1 ≤ x := by
          have := hsub''.subset hx
          rw [List.mem_map] at this
          rcases this with ⟨u, _, rfl⟩; omega
        have hy' : 1 ≤ y := by
          have := hsub''.subset hy
          rw [List.mem_map] at this
          rcases this with ⟨u, _, rfl⟩; omega
        omega
    | cons_cons _ hsub' =>
      rename_i sub'
      rw [List.pairwise_cons] at hpw
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      refine ⟨sub'.map (· - 1), ?_, by simp [hlen], ?_⟩
      · have hm := hsub'.map (· - 1)
        simpa [List.map_map, Function.comp_def] using hm
      · rw [List.pairwise_map]
        refine hpw.2.imp_of_mem (fun {x y} hx hy hxy => ?_)
        have hx' : 1 ≤ x := by
          have := hsub'.subset hx
          rw [List.mem_map] at this
          rcases this with ⟨u, _, rfl⟩; omega
        have hy' : 1 ≤ y := by
          have := hsub'.subset hy
          rw [List.mem_map] at this
          rcases this with ⟨u, _, rfl⟩; omega
        omega
  · rintro ⟨sub, hsub, hlen, hpw⟩
    refine ⟨0 :: sub.map (· + 1), List.Sublist.cons_cons 0 (hsub.map (· + 1)), by simp [hlen], ?_⟩
    rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [List.mem_map] at hy
      rcases hy with ⟨u, _, rfl⟩; omega
    · rw [List.pairwise_map]
      exact hpw.imp (fun h => by omega)

theorem hasDecRun_zero_cons_shift {d : ℕ} (hd : 2 ≤ d) (s : List ℕ) :
    HasDecRun d (0 :: s.map (· + 1)) ↔ HasDecRun d s := by
  constructor
  · rintro ⟨sub, hsub, hlen, hpw⟩
    cases hsub with
    | cons _ hsub' =>
      refine ⟨sub.map (· - 1), ?_, by simp [hlen], ?_⟩
      · have hm := hsub'.map (· - 1)
        simpa [List.map_map, Function.comp_def] using hm
      · rw [List.pairwise_map]
        refine hpw.imp_of_mem (fun {x y} hx hy hxy => ?_)
        have hx' : 1 ≤ x := by
          have := hsub'.subset hx
          rw [List.mem_map] at this
          rcases this with ⟨u, _, rfl⟩; omega
        have hy' : 1 ≤ y := by
          have := hsub'.subset hy
          rw [List.mem_map] at this
          rcases this with ⟨u, _, rfl⟩; omega
        omega
    | cons_cons _ hsub' =>
      rename_i sub'
      cases sub' with
      | nil => simp at hlen; omega
      | cons y ys =>
        rw [List.pairwise_cons] at hpw
        have h0gt : 0 > y := hpw.1 y List.mem_cons_self
        omega
  · rintro ⟨sub, hsub, hlen, hpw⟩
    refine ⟨sub.map (· + 1), List.Sublist.cons 0 (hsub.map (· + 1)), by simp [hlen], ?_⟩
    rw [List.pairwise_map]
    exact hpw.imp (fun h => by omega)

theorem isTerminal_zero_cons_shift {a d : ℕ} (hd : 2 ≤ d) (s : List ℕ) :
    IsTerminal (a + 1) d (0 :: s.map (· + 1)) ↔ IsTerminal a d s := by
  simp only [IsTerminal, hasIncRun_zero_cons_shift, hasDecRun_zero_cons_shift hd]

theorem misere_shift_zero_cons {a d : ℕ} (hd : 2 ≤ d) :
    (∀ s : List ℕ, MisereWin a d s → MisereWin (a + 1) d (0 :: s.map (· + 1))) ∧
    (∀ s : List ℕ, MisereLoss a d s → MisereLoss (a + 1) d (0 :: s.map (· + 1))) := by
  refine ⟨fun s hw => ?_, fun s hl => ?_⟩
  · exact @MisereWin.rec ℕ _ a d
      (motive_1 := fun s _ => MisereWin (a + 1) d (0 :: s.map (· + 1)))
      (motive_2 := fun s _ => MisereLoss (a + 1) d (0 :: s.map (· + 1)))
      (fun {s} x hx hnt _ ih => by
        have hx' : x + 1 ∉ 0 :: s.map (· + 1) := by
          simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          exact ⟨by omega, fun y hy h => hx ((Nat.succ.inj h) ▸ hy)⟩
        have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by
          simp
        refine MisereWin.mk (x + 1) hx' ?_ ?_
        · rw [happ, isTerminal_zero_cons_shift hd]; exact hnt
        · rw [happ]; exact ih)
      (fun {s} _ ih => by
        refine MisereLoss.mk (fun y hy hnt => ?_)
        cases y with
        | zero => exact absurd List.mem_cons_self hy
        | succ x =>
          have hx : x ∉ s := fun h => hy (List.mem_cons_of_mem 0 (List.mem_map_of_mem h))
          have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by
            simp
          rw [happ] at hnt ⊢
          rw [isTerminal_zero_cons_shift hd] at hnt
          exact ih x hx hnt)
      s hw
  · exact @MisereLoss.rec ℕ _ a d
      (motive_1 := fun s _ => MisereWin (a + 1) d (0 :: s.map (· + 1)))
      (motive_2 := fun s _ => MisereLoss (a + 1) d (0 :: s.map (· + 1)))
      (fun {s} x hx hnt _ ih => by
        have hx' : x + 1 ∉ 0 :: s.map (· + 1) := by
          simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          exact ⟨by omega, fun y hy h => hx ((Nat.succ.inj h) ▸ hy)⟩
        have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by
          simp
        refine MisereWin.mk (x + 1) hx' ?_ ?_
        · rw [happ, isTerminal_zero_cons_shift hd]; exact hnt
        · rw [happ]; exact ih)
      (fun {s} _ ih => by
        refine MisereLoss.mk (fun y hy hnt => ?_)
        cases y with
        | zero => exact absurd List.mem_cons_self hy
        | succ x =>
          have hx : x ∉ s := fun h => hy (List.mem_cons_of_mem 0 (List.mem_map_of_mem h))
          have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by
            simp
          rw [happ] at hnt ⊢
          rw [isTerminal_zero_cons_shift hd] at hnt
          exact ih x hx hnt)
      s hl

/-- **Smallest-card lifting on `ℕ`** (adapted from the finite normal-play argument in Albert et al.
2009, §4.1): if Second Player wins misère `(a, d)` on `ℕ` (with `1 ≤ a`, `2 ≤ d`), then First
Player wins misère `(a + 1, d)` on `ℕ` by opening with `0`. -/
theorem nat_misere_lift {a d : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d)
    (hloss : MisereLoss a d ([] : List ℕ)) :
    MisereWin (a + 1) d ([] : List ℕ) := by
  refine MisereWin.mk 0 (by simp) ?_ ?_
  · change ¬ IsTerminal (a + 1) d (0 :: ([] : List ℕ).map (· + 1))
    rw [isTerminal_zero_cons_shift hd]
    exact not_isTerminal_nil ha (by omega)
  · exact (misere_shift_zero_cons hd).2 [] hloss

end NatLift

/-! ### Hand Case: Misère `(3, 3)` on `ℤ` vs `ℚ` -/

section HandCase33

private theorem not_hasIncRun_3_of_len_le_2 {α : Type*} [LinearOrder α] {r : List α}
    (h : r.length ≤ 2) : ¬ HasIncRun 3 r := by
  rintro ⟨sub, hsub, hlen, _⟩
  have := hsub.length_le
  omega

private theorem not_hasDecRun_3_of_len_le_2 {α : Type*} [LinearOrder α] {r : List α}
    (h : r.length ≤ 2) : ¬ HasDecRun 3 r := by
  rintro ⟨sub, hsub, hlen, _⟩
  have := hsub.length_le
  omega

private theorem not_isTerminal_3_3_triple {α : Type*} [LinearOrder α] {x y z : α}
    (hinc : ¬ (x < y ∧ y < z)) (hdec : ¬ (x > y ∧ y > z)) :
    ¬ IsTerminal 3 3 [x, y, z] := by
  rintro (⟨sub, hsub, hlen, hpw⟩ | ⟨sub, hsub, hlen, hpw⟩)
  · have heq : sub = [x, y, z] := List.Sublist.eq_of_length hsub (by simp [hlen])
    subst heq
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    exact hinc ⟨hpw.1.1, hpw.2.1⟩
  · have heq : sub = [x, y, z] := List.Sublist.eq_of_length hsub (by simp [hlen])
    subst heq
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    exact hdec ⟨hpw.1.1, hpw.2.1⟩

private theorem pairwise_triple {α : Type*} {R : α → α → Prop} {a b c : α}
    (h1 : R a b) (h2 : R a c) (h3 : R b c) : List.Pairwise R [a, b, c] :=
  List.Pairwise.cons (by simp [h1, h2])
    (List.Pairwise.cons (by simp [h3]) (List.Pairwise.cons (by simp) List.Pairwise.nil))

/-- After `[0, 1, -1]` on `ℤ`, every unused integer completes a 3-run. -/
theorem misere_3_3_Z_0_1_neg1_all_term (x : ℤ) (hx : x ∉ ([0, 1, -1] : List ℤ)) :
    IsTerminal 3 3 ([0, 1, -1] ++ [x]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  rcases hx with ⟨h0, h1, hm1⟩
  by_cases hgt : (1 : ℤ) < x
  · left
    refine ⟨[0, 1, x], ?_, rfl, pairwise_triple (by omega) (by omega) (by omega)⟩
    simp only [List.cons_append, List.nil_append]
    exact List.Sublist.cons_cons 0
      (List.Sublist.cons_cons 1 (List.Sublist.cons (-1) (List.Sublist.refl [x])))
  · right
    have hlt : x < -1 := by omega
    refine ⟨[1, -1, x], ?_, rfl, pairwise_triple (by omega) (by omega) (by omega)⟩
    simp only [List.cons_append, List.nil_append]
    exact List.Sublist.cons 0
      (List.Sublist.cons_cons 1 (List.Sublist.cons_cons (-1) (List.Sublist.refl [x])))

private theorem sublist_four_len_three {α : Type*} {a b c d : α} {sub : List α}
    (hsub : sub.Sublist [a, b, c, d]) (hlen : sub.length = 3) :
    sub = [a, b, c] ∨ sub = [a, b, d] ∨ sub = [a, c, d] ∨ sub = [b, c, d] := by
  cases hsub with
  | cons _ h1 =>
    have := List.Sublist.eq_of_length h1 (by simp; omega)
    exact Or.inr (Or.inr (Or.inr this))
  | cons_cons _ h1 =>
    simp only [List.length_cons] at hlen
    cases h1 with
    | cons _ h2 =>
      have := List.Sublist.eq_of_length h2 (by simp; omega)
      exact Or.inr (Or.inr (Or.inl (by rw [this])))
    | cons_cons _ h2 =>
      simp only [List.length_cons] at hlen
      cases h2 with
      | cons _ h3 =>
        have := List.Sublist.eq_of_length h3 (by simp; omega)
        exact Or.inr (Or.inl (by rw [this]))
      | cons_cons _ h3 =>
        simp only [List.length_cons] at hlen
        cases h3 with
        | cons _ h4 =>
          rw [List.sublist_nil.mp h4]
          exact Or.inl rfl
        | cons_cons _ h4 =>
          simp [List.sublist_nil.mp h4] at hlen

/-- By contrast, on `ℚ`, playing `1/2` after `[0, 1, -1]` is safe (completes no 3-run). -/
theorem misere_3_3_Q_0_1_neg1_half_safe :
    ¬ IsTerminal 3 3 ([0, 1, -1, (1 / 2 : ℚ)] : List ℚ) := by
  rintro (⟨sub, hsub, hlen, hpw⟩ | ⟨sub, hsub, hlen, hpw⟩)
  · rcases sublist_four_len_three hsub hlen with rfl | rfl | rfl | rfl <;>
      norm_num [List.pairwise_cons] at hpw
  · rcases sublist_four_len_three hsub hlen with rfl | rfl | rfl | rfl <;>
      norm_num [List.pairwise_cons] at hpw

/-- **Hand case**: First Player wins misère `(3, 3)` on `ℤ`.
Strategy: open with `0`; if Second Player plays `1` reply `-1`; if `x ≥ 2` reply `1`;
if `-1` reply `1`; if `x ≤ -2` reply `-1`. In every case, no unused integer survives move 4. -/
theorem misere_3_3_Z_first_wins : MisereWin 3 3 ([] : List ℤ) := by
  refine MisereWin.mk 0 (by simp) (by
    rintro (h | h)
    · exact not_hasIncRun_3_of_len_le_2 (by simp) h
    · exact not_hasDecRun_3_of_len_le_2 (by simp) h) ?_
  refine MisereLoss.mk (fun x hx _ => ?_)
  have hx0 : x ≠ 0 := by simpa using hx
  by_cases hpos : (0 : ℤ) < x
  · by_cases hx1 : x = 1
    · subst hx1
      refine MisereWin.mk (-1) (by simp) (not_isTerminal_3_3_triple (by omega) (by omega)) ?_
      exact MisereLoss.mk (fun y hy hnt => absurd (misere_3_3_Z_0_1_neg1_all_term y hy) hnt)
    · refine MisereWin.mk 1 (by simp; omega) (not_isTerminal_3_3_triple (by omega) (by omega)) ?_
      refine MisereLoss.mk (fun y hy hnt => absurd ?_ hnt)
      simp only [List.cons_append, List.nil_append] at hy ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rcases hy with ⟨hy0, hyx, hy1⟩
      by_cases hygt : (1 : ℤ) < y
      · left
        refine ⟨[0, 1, y], ?_, rfl, pairwise_triple (by omega) (by omega) (by omega)⟩
        exact List.Sublist.cons_cons 0
          (List.Sublist.cons x (List.Sublist.cons_cons 1 (List.Sublist.refl [y])))
      · right
        have hylt : y < 0 := by omega
        refine ⟨[x, 1, y], ?_, rfl, pairwise_triple (by omega) (by omega) (by omega)⟩
        exact List.Sublist.cons 0
          (List.Sublist.cons_cons x (List.Sublist.cons_cons 1 (List.Sublist.refl [y])))
  · have hneg : x < 0 := by omega
    by_cases hxm1 : x = -1
    · subst hxm1
      refine MisereWin.mk 1 (by simp) (not_isTerminal_3_3_triple (by omega) (by omega)) ?_
      refine MisereLoss.mk (fun y hy hnt => absurd ?_ hnt)
      simp only [List.cons_append, List.nil_append] at hy ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rcases hy with ⟨hy0, hym1, hy1⟩
      by_cases hygt : (1 : ℤ) < y
      · left
        refine ⟨[-1, 1, y], ?_, rfl, pairwise_triple (by omega) (by omega) (by omega)⟩
        exact List.Sublist.cons 0
          (List.Sublist.cons_cons (-1) (List.Sublist.cons_cons 1 (List.Sublist.refl [y])))
      · right
        have hylt : y < -1 := by omega
        refine ⟨[0, -1, y], ?_, rfl, pairwise_triple (by omega) (by omega) (by omega)⟩
        exact List.Sublist.cons_cons 0
          (List.Sublist.cons_cons (-1) (List.Sublist.cons 1 (List.Sublist.refl [y])))
    · refine MisereWin.mk (-1) (by simp; omega) (not_isTerminal_3_3_triple (by omega) (by omega)) ?_
      refine MisereLoss.mk (fun y hy hnt => absurd ?_ hnt)
      simp only [List.cons_append, List.nil_append] at hy ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rcases hy with ⟨hy0, hyx, hym1⟩
      by_cases hylt : y < -1
      · right
        refine ⟨[0, -1, y], ?_, rfl, pairwise_triple (by omega) (by omega) (by omega)⟩
        exact List.Sublist.cons_cons 0
          (List.Sublist.cons x (List.Sublist.cons_cons (-1) (List.Sublist.refl [y])))
      · left
        have hygt : (0 : ℤ) < y := by omega
        refine ⟨[x, -1, y], ?_, rfl, pairwise_triple (by omega) (by omega) (by omega)⟩
        exact List.Sublist.cons 0
          (List.Sublist.cons_cons x (List.Sublist.cons_cons (-1) (List.Sublist.refl [y])))

end HandCase33

end RunGameZ
