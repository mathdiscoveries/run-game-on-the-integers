/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.BlockGame

import Mathlib.Tactic

/-!
# Normal-Play Base-1 Root-Cap Bisimulation on Finite Decks (`Fin n`)

Formalizes the unconditional base-1 root-cap bisimulation for normal play `(a, d)`
on arbitrary finite linear orders (in particular `Fin n`), complementing the misère
finite-deck realization `matches_nil_fin_ge` in `RunGameZ.MaxLeanKernel`.

Key components:
- `cap1 a d f g`: base-1 normal-play fiber cap
  `2 * Nat.choose ((a - f - 1) + (d - g - 1)) (a - f - 1) - 1` on live labels
  (`f + 1 < a ∧ g + 1 < d`), and `1` on dead labels (`f + 1 ≥ a ∨ g + 1 ≥ d`).
  Proves `cap1_eq_two_mul_cap_add_one`, `cap1_dead`, `cap1_pos`, `cap1_recurrence`,
  `cap1_anti_left`, `cap1_anti_right`, `cap1_anti`, `cap1_ge_erdos_szekeres`, and
  `cap1_6_5_zero_zero : cap1 6 5 0 0 = 251`.
- `normal_fintype_determinacy`, `normal_fin_determinacy`, `normal_fin_nil_determinacy`,
  `normalLoss_fin_iff_not_normalWin`: normal-play determinacy for `1 ≤ a`, `1 ≤ d` on finite
  decks of size at least `(a - 1) * (d - 1) + 1` (for duplicate-free nonterminal rows `r`,
  and in particular from `[]`).
- `Base1Equiv`: symmetric fiber-cardinality equivalence truncated at `cap1 a d f g`
  (preserving nonemptiness of every dead fiber via `cap1 ≥ 1`), proved closed under
  non-terminal move matching (`base1Equiv_step`) and yielding full normal-play
  outcome equivalence (`base1Equiv_normal_iff`).
- `normal_fin_ge_cap1_equiv`, `normal_fin_ge_cap1_iff`, and `normal_6_5_fin_ge_251_iff`:
  unconditional finite-deck stabilization for normal play `(a, d)` (`1 ≤ a`, `1 ≤ d`) at
  `n ≥ cap1 a d 0 0`, and in particular for normal `(6, 5)` at `n ≥ 251`.
- `MatchesBase1`, `matchesBase1_nil_fin` (`2 ≤ a`, `2 ≤ d`, `1 ≤ n`), `matchesBase1_nil_fin_ge`
  (`2 ≤ a`, `2 ≤ d`, `n ≥ cap1 a d 0 0`), and `matchesBase1_normal_iff`: the direct `BlockPos`
  analogue of `Matches` and `matches_nil_fin` / `matches_nil_fin_ge` under the base-1
  normal-play cap `cap1`.
-/

@[expose] public section

namespace RunGameZ

/-! ### 1. Base-1 Normal-Play Cap Function `cap1` -/

/-- Base-1 normal-play fiber cap `C^{(1)}_{a,d}(f, g)`:
`2 * Nat.choose ((a - f - 1) + (d - g - 1)) (a - f - 1) - 1` on live labels
(`f + 1 < a ∧ g + 1 < d`), and `1` on dead labels (`f + 1 ≥ a ∨ g + 1 ≥ d`). -/
def cap1 (a d f g : ℕ) : ℕ :=
  if f + 1 < a ∧ g + 1 < d then
    2 * Nat.choose ((a - f - 1) + (d - g - 1)) (a - f - 1) - 1
  else 1

theorem cap1_dead {a d f g : ℕ} (h : ¬ (f + 1 < a ∧ g + 1 < d)) : cap1 a d f g = 1 := by
  simp [cap1, h]

theorem cap1_eq_two_mul_cap_add_one (a d f g : ℕ) :
    cap1 a d f g = 2 * cap a d f g + 1 := by
  by_cases h : f + 1 < a ∧ g + 1 < d
  · have hc : 1 ≤ cap a d f g := cap_pos h.1 h.2
    simp only [cap1, cap, h, and_self, ↓reduceIte] at hc ⊢
    omega
  · simp [cap1, cap, h]

theorem cap1_pos (a d f g : ℕ) : 1 ≤ cap1 a d f g := by
  rw [cap1_eq_two_mul_cap_add_one]
  omega

/-- Fundamental base-1 recurrence: for every live label `(f, g)`,
`cap1 a d f g = cap1 a d (f + 1) g + cap1 a d f (g + 1) + 1`. -/
theorem cap1_recurrence {a d f g : ℕ} (hf : f + 1 < a) (hg : g + 1 < d) :
    cap1 a d f g = cap1 a d (f + 1) g + cap1 a d f (g + 1) + 1 := by
  simp only [cap1_eq_two_mul_cap_add_one]
  have h := cap_recurrence hf hg
  omega

theorem cap1_anti_left {a d f g : ℕ} : cap1 a d (f + 1) g ≤ cap1 a d f g := by
  simp only [cap1_eq_two_mul_cap_add_one]
  have h : cap a d (f + 1) g ≤ cap a d f g := cap_anti_left
  omega

theorem cap1_anti_right {a d f g : ℕ} : cap1 a d f (g + 1) ≤ cap1 a d f g := by
  simp only [cap1_eq_two_mul_cap_add_one]
  have h : cap a d f (g + 1) ≤ cap a d f g := cap_anti_right
  omega

theorem cap1_anti {a d f₁ g₁ f₂ g₂ : ℕ} (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    cap1 a d f₂ g₂ ≤ cap1 a d f₁ g₁ := by
  simp only [cap1_eq_two_mul_cap_add_one]
  have h : cap a d f₂ g₂ ≤ cap a d f₁ g₁ := cap_anti hf hg
  omega

private theorem mul_add_one_le_two_choose_sub_one :
    ∀ x y : ℕ, x * y + 1 ≤ 2 * Nat.choose (x + y) x - 1 := by
  intro x
  induction x with
  | zero =>
    intro y
    simp
  | succ x ihx =>
    intro y
    induction y with
    | zero =>
      simp
    | succ y ihy =>
      have h1 : x * (y + 1) + 1 ≤ 2 * Nat.choose (x + (y + 1)) x - 1 := ihx (y + 1)
      have h2 : (x + 1) * y + 1 ≤ 2 * Nat.choose ((x + 1) + y) (x + 1) - 1 := ihy
      have heq1 : (x + 1) + y = x + (y + 1) := by omega
      have heq2 : (x + 1) + (y + 1) = (x + (y + 1)) + 1 := by omega
      have hchoose : Nat.choose ((x + 1) + (y + 1)) (x + 1) =
          Nat.choose (x + (y + 1)) x + Nat.choose (x + (y + 1)) (x + 1) := by
        rw [heq2, Nat.choose_succ_succ]
      rw [heq1] at h2
      have hp1 : 1 ≤ Nat.choose (x + (y + 1)) x := Nat.choose_pos (by omega)
      have hp2 : 1 ≤ Nat.choose (x + (y + 1)) (x + 1) := Nat.choose_pos (by omega)
      rw [hchoose]
      have hmul1 : (x + 1) * (y + 1) = x * y + x + y + 1 := by ring
      have hmul2 : x * (y + 1) = x * y + x := by ring
      have hmul3 : (x + 1) * y = x * y + y := by ring
      omega

/-- For `1 ≤ a`, `1 ≤ d`, the root base-1 cap always exceeds or equals the Erdős–Szekeres bound
`(a - 1) * (d - 1) + 1`. -/
theorem cap1_ge_erdos_szekeres {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) :
    (a - 1) * (d - 1) + 1 ≤ cap1 a d 0 0 := by
  by_cases h : 0 + 1 < a ∧ 0 + 1 < d
  · simp only [cap1, h, and_self, ↓reduceIte, Nat.sub_zero]
    exact mul_add_one_le_two_choose_sub_one (a - 1) (d - 1)
  · rw [cap1_dead h]
    have h0 : a - 1 = 0 ∨ d - 1 = 0 := by omega
    rcases h0 with ha0 | hd0
    · simp [ha0]
    · simp [hd0]

/-- Exact root base-1 normal-play cap for `(6, 5)`: `2 * C(9, 5) - 1 = 251`. -/
theorem cap1_6_5_zero_zero : cap1 6 5 0 0 = 251 := by decide

/-! ### 2. Normal-Play Determinacy on Finite Decks -/

theorem exists_notMem_of_length_lt_card {α : Type*} [Fintype α]
    {r : List α} (hlt : r.length < Fintype.card α) : ∃ x : α, x ∉ r := by
  classical
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset α) ⊆ r.toFinset := fun x _ => List.mem_toFinset.mpr (hall x)
  have hcard : Fintype.card α ≤ r.toFinset.card := Finset.card_le_card hsub
  have hle : r.toFinset.card ≤ r.length := List.toFinset_card_le r
  omega

/-- **Normal determinacy on finite linear orders** (`1 ≤ a`, `1 ≤ d`): when
`Fintype.card α ≥ (a - 1) * (d - 1) + 1`, every non-terminal `Nodup` position is either a
normal win or a normal loss (deck exhaustion cannot occur before a terminal run). -/
theorem normal_fintype_determinacy {α : Type*} [LinearOrder α] [Fintype α]
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hcard : (a - 1) * (d - 1) + 1 ≤ Fintype.card α)
    {r : List α} (hnodup : r.Nodup) (hnt : ¬ IsTerminal a d r) :
    NormalWin a d r ∨ NormalLoss a d r := by
  suffices ∀ k : ℕ, ∀ r : List α, r.Nodup → ¬ IsTerminal a d r →
      (a - 1) * (d - 1) + 1 - r.length ≤ k →
      NormalWin a d r ∨ NormalLoss a d r by
    exact this ((a - 1) * (d - 1) + 1 - r.length) r hnodup hnt le_rfl
  intro k
  induction k with
  | zero =>
    intro r hnodup hnt hlen
    exact absurd (erdos_szekeres_run ha hd hnodup (by omega)) hnt
  | succ k ih =>
    intro r hnodup hnt hlen
    by_cases hterm : ∃ x : α, x ∉ r ∧ IsTerminal a d (r ++ [x])
    · rcases hterm with ⟨x, hx, ht⟩
      exact Or.inl (NormalWin.term x hx ht)
    · by_cases hstep : ∃ x : α, x ∉ r ∧ ¬ IsTerminal a d (r ++ [x]) ∧ NormalLoss a d (r ++ [x])
      · rcases hstep with ⟨x, hx, hnt', hloss⟩
        exact Or.inl (NormalWin.step x hx hnt' hloss)
      · right
        have hr_le : r.length ≤ (a - 1) * (d - 1) := by
          by_contra hgt
          exact hnt (erdos_szekeres_run ha hd hnodup (by omega))
        obtain ⟨x₀, hx₀⟩ := exists_notMem_of_length_lt_card (by omega : r.length < Fintype.card α)
        refine NormalLoss.mk ⟨x₀, hx₀⟩ (fun x hx ht => hterm ⟨x, hx, ht⟩) (fun x hx => ?_)
        have hnt' : ¬ IsTerminal a d (r ++ [x]) := fun ht => hterm ⟨x, hx, ht⟩
        have hnodup' : (r ++ [x]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnodup, List.nodup_singleton x, fun y hy z hz => by
            simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx (h ▸ hy)⟩
        have hlen' : (r ++ [x]).length ≤ (a - 1) * (d - 1) := by
          by_contra hgt
          exact hnt' (erdos_szekeres_run ha hd hnodup' (by omega))
        have hfuel : (a - 1) * (d - 1) + 1 - (r ++ [x]).length ≤ k := by
          simp only [List.length_append, List.length_singleton] at hlen' ⊢
          omega
        rcases ih (r ++ [x]) hnodup' hnt' hfuel with hw | hl
        · exact hw
        · exact absurd ⟨x, hx, hnt', hl⟩ hstep

/-- Normal determinacy on `Fin n` (`1 ≤ a`, `1 ≤ d`) for every non-terminal `Nodup` position when
`n ≥ (a - 1) * (d - 1) + 1`. -/
theorem normal_fin_determinacy {a d n : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hn : (a - 1) * (d - 1) + 1 ≤ n)
    {r : List (Fin n)} (hnodup : r.Nodup) (hnt : ¬ IsTerminal a d r) :
    NormalWin a d r ∨ NormalLoss a d r :=
  normal_fintype_determinacy ha hd (by simpa [Fintype.card_fin] using hn) hnodup hnt

/-- Empty-row normal determinacy on `Fin n` (`1 ≤ a`, `1 ≤ d`) for `n ≥ (a - 1) * (d - 1) + 1`. -/
theorem normal_fin_nil_determinacy {a d n : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hn : (a - 1) * (d - 1) + 1 ≤ n) :
    NormalWin a d ([] : List (Fin n)) ∨ NormalLoss a d ([] : List (Fin n)) :=
  normal_fin_determinacy ha hd hn List.nodup_nil (not_isTerminal_nil ha hd)

theorem normalLoss_fin_iff_not_normalWin {a d n : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hn : (a - 1) * (d - 1) + 1 ≤ n)
    {r : List (Fin n)} (hnodup : r.Nodup) (hnt : ¬ IsTerminal a d r) :
    NormalLoss a d r ↔ ¬ NormalWin a d r :=
  ⟨not_normalWin_of_normalLoss,
   fun hnw => (normal_fin_determinacy ha hd hn hnodup hnt).resolve_left hnw⟩

/-! ### 3. Base-1 Normal-Play Bisimulation on Finite Linear Orders -/

/-- Base-1 normal-play equivalence between rows `r₁ : List α₁` and `r₂ : List α₂`:
for every label `(f, g)` (both live and dead), the fiber sizes agree when truncated at
`cap1 a d f g`. Since `1 ≤ cap1 a d f g` everywhere, nonemptiness of every dead fiber
(and hence immediate winning moves and unused-card existence) is preserved identically. -/
def Base1Equiv (a d : ℕ) {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    (r₁ : List α₁) (r₂ : List α₂) : Prop :=
  ∀ f g : ℕ, min (Fiber r₁ f g).ncard (cap1 a d f g) = min (Fiber r₂ f g).ncard (cap1 a d f g)

theorem Base1Equiv.symm {a d : ℕ} {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    {r₁ : List α₁} {r₂ : List α₂} (h : Base1Equiv a d r₁ r₂) : Base1Equiv a d r₂ r₁ :=
  fun f g => (h f g).symm

private theorem fiber_nonempty_iff_of_base1Equiv {a d : ℕ} {α₁ α₂ : Type*}
    [LinearOrder α₁] [Finite α₁] [LinearOrder α₂] [Finite α₂]
    {r₁ : List α₁} {r₂ : List α₂} (h : Base1Equiv a d r₁ r₂) (f g : ℕ) :
    (Fiber r₁ f g).Nonempty ↔ (Fiber r₂ f g).Nonempty := by
  have hfin₁ : (Fiber r₁ f g).Finite := Set.toFinite _
  have hfin₂ : (Fiber r₂ f g).Finite := Set.toFinite _
  have hc : 1 ≤ cap1 a d f g := cap1_pos a d f g
  have hmin := h f g
  constructor
  · intro hne
    have hpos₁ : 1 ≤ (Fiber r₁ f g).ncard := by
      have h0 : (Fiber r₁ f g).ncard ≠ 0 := fun hz =>
        hne.ne_empty ((Set.ncard_eq_zero hfin₁).mp hz)
      omega
    have hpos₂ : (Fiber r₂ f g).ncard ≠ 0 := by omega
    exact Set.nonempty_of_ncard_ne_zero hpos₂
  · intro hne
    have hpos₂ : 1 ≤ (Fiber r₂ f g).ncard := by
      have h0 : (Fiber r₂ f g).ncard ≠ 0 := fun hz =>
        hne.ne_empty ((Set.ncard_eq_zero hfin₂).mp hz)
      omega
    have hpos₁ : (Fiber r₁ f g).ncard ≠ 0 := by omega
    exact Set.nonempty_of_ncard_ne_zero hpos₁

def base1Contrib {α : Type*} [LinearOrder α]
    (r : List α) (v : α) (fg fg' p : ℕ × ℕ) : Set α :=
  if p = fg then
    (if (fg.1, fg.2 + 1) = fg' then {u ∈ Fiber r fg.1 fg.2 | u < v} else ∅) ∪
    (if (fg.1 + 1, fg.2) = fg' then {u ∈ Fiber r fg.1 fg.2 | v < u} else ∅)
  else if p.1 ≤ fg.1 ∧ fg.2 ≤ p.2 then
    if (p.1, max p.2 (fg.2 + 1)) = fg' then Fiber r p.1 p.2 else ∅
  else
    if (max p.1 (fg.1 + 1), p.2) = fg' then Fiber r p.1 p.2 else ∅

theorem base1Contrib_subset_fiber {α : Type*} [LinearOrder α]
    (r : List α) (v : α) (fg fg' p : ℕ × ℕ) :
    base1Contrib r v fg fg' p ⊆ Fiber r p.1 p.2 := by
  unfold base1Contrib
  by_cases h1 : p = fg
  · subst h1
    simp only [↓reduceIte]
    intro u hu
    rcases hu with h | h
    · split_ifs at h; exact h.1; exact h.elim
    · split_ifs at h; exact h.1; exact h.elim
  · simp only [h1, ↓reduceIte]
    split_ifs <;>
      [exact Set.Subset.rfl; exact Set.empty_subset _;
       exact Set.Subset.rfl; exact Set.empty_subset _]

theorem fiber_disjoint_ne {α : Type*} [LinearOrder α]
    {r : List α} {p q : ℕ × ℕ} (hne : p ≠ q) :
    Disjoint (Fiber r p.1 p.2) (Fiber r q.1 q.2) :=
  Set.disjoint_left.mpr fun _ hp hq =>
    hne (Prod.ext (hp.2.1.symm.trans hq.2.1) (hp.2.2.symm.trans hq.2.2))

theorem ncard_biUnion_finset_pairwise {α ι : Type*} [Finite α] [DecidableEq ι]
    (S : Finset ι) (F : ι → Set α)
    (hdisj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (F p) (F q)) :
    (⋃ p ∈ S, F p).ncard = ∑ p ∈ S, (F p).ncard := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hdisj_s : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (F p) (F q) :=
      fun p hp q hq hpq =>
        hdisj p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hpq
    have hunion : (⋃ p ∈ insert x s, F p) = F x ∪ ⋃ p ∈ s, F p := by
      ext u; simp [Finset.mem_insert]
    have hdisj_x : Disjoint (F x) (⋃ p ∈ s, F p) := by
      refine Set.disjoint_left.mpr fun u hux hus => ?_
      simp only [Set.mem_iUnion, exists_prop] at hus
      rcases hus with ⟨p, hps, hup⟩
      have hne : x ≠ p := fun h => hxs (h ▸ hps)
      exact Set.disjoint_left.mp
        (hdisj x (Finset.mem_insert_self x s) p (Finset.mem_insert_of_mem hps) hne) hux hup
    rw [hunion, Set.ncard_union_eq hdisj_x (Set.toFinite _) (Set.toFinite _),
      Finset.sum_insert hxs, ih hdisj_s]

theorem finset_sum_min_eq {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a b : ι → ℕ) (c : ℕ)
    (h : ∀ p ∈ S, min (a p) c = min (b p) c) :
    min (∑ p ∈ S, a p) c = min (∑ p ∈ S, b p) c := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
    have hx := h x (Finset.mem_insert_self x s)
    have hs := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    omega

theorem fiber_append_eq_biUnion {α : Type*} [LinearOrder α]
    {r : List α} {fg : ℕ × ℕ} {v : α} (hv : v ∈ Fiber r fg.1 fg.2) (fg' : ℕ × ℕ) :
    Fiber (r ++ [v]) fg'.1 fg'.2 =
      ⋃ p ∈ (Finset.range (fg'.1 + 1) ×ˢ Finset.range (fg'.2 + 1)),
        base1Contrib r v fg fg' p := by
  ext u
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hu_not, hinc', hdec'⟩
    have hu_r : u ∉ r := fun h => hu_not (List.mem_append_left [v] h)
    have huv_ne : u ≠ v := fun h => hu_not (List.mem_append_right r (by simp [h]))
    let f₂ := incEnd r u
    let g₂ := decEnd r u
    have hu_fib : u ∈ Fiber r f₂ g₂ := ⟨hu_r, rfl, rfl⟩
    rw [incEnd_append_singleton, hv.2.1] at hinc'
    rw [decEnd_append_singleton, hv.2.2] at hdec'
    have hf₂_le : f₂ < fg'.1 + 1 := by
      split_ifs at hinc'
      · have : f₂ ≤ max f₂ (fg.1 + 1) := le_max_left _ _; omega
      · omega
    have hg₂_le : g₂ < fg'.2 + 1 := by
      split_ifs at hdec'
      · have : g₂ ≤ max g₂ (fg.2 + 1) := le_max_left _ _; omega
      · omega
    refine ⟨(f₂, g₂), ⟨hf₂_le, hg₂_le⟩, ?_⟩
    unfold base1Contrib
    rcases lt_or_gt_of_ne huv_ne with huv | hvu
    · simp only [not_lt.mpr (le_of_lt huv), ↓reduceIte] at hinc'
      simp only [huv, ↓reduceIte] at hdec'
      by_cases h1 : (f₂, g₂) = fg
      · simp only [h1, ↓reduceIte]; left
        rcases Prod.mk.inj h1 with ⟨rf, rg⟩
        have hfg'_eq : (fg.1, fg.2 + 1) = fg' := by
          apply Prod.ext
          · omega
          · change max g₂ (fg.2 + 1) = fg'.2 at hdec'; omega
        simp only [hfg'_eq, ↓reduceIte]
        exact ⟨by rw [← rf, ← rg]; exact hu_fib, huv⟩
      · simp only [h1, ↓reduceIte]
        have hord := (fiber_lt_iff hu_fib hv h1).mp huv
        simp only [hord, and_self, ↓reduceIte]
        have hfg'_eq : (f₂, max g₂ (fg.2 + 1)) = fg' := Prod.ext hinc' hdec'
        simp only [hfg'_eq, ↓reduceIte]
        exact hu_fib
    · simp only [hvu, ↓reduceIte] at hinc'
      simp only [not_lt.mpr (le_of_lt hvu), ↓reduceIte] at hdec'
      by_cases h1 : (f₂, g₂) = fg
      · simp only [h1, ↓reduceIte]; right
        rcases Prod.mk.inj h1 with ⟨rf, rg⟩
        have hfg'_eq : (fg.1 + 1, fg.2) = fg' := by
          apply Prod.ext
          · change max f₂ (fg.1 + 1) = fg'.1 at hinc'; omega
          · omega
        simp only [hfg'_eq, ↓reduceIte]
        exact ⟨by rw [← rf, ← rg]; exact hu_fib, hvu⟩
      · simp only [h1, ↓reduceIte]
        have hord := (fiber_lt_iff hv hu_fib (Ne.symm h1)).mp hvu
        have hnot : ¬ (f₂ ≤ fg.1 ∧ fg.2 ≤ g₂) := fun ⟨a1, a2⟩ =>
          h1 (Prod.ext (le_antisymm a1 hord.1) (le_antisymm hord.2 a2))
        simp only [hnot, ↓reduceIte]
        have hfg'_eq : (max f₂ (fg.1 + 1), g₂) = fg' := Prod.ext hinc' hdec'
        simp only [hfg'_eq, ↓reduceIte]
        exact hu_fib
  · rintro ⟨p, _, hu⟩
    unfold base1Contrib at hu
    by_cases h1 : p = fg
    · subst h1
      simp only [↓reduceIte] at hu
      rcases hu with hleft | hright
      · split_ifs at hleft with heq
        · rcases Prod.mk.inj heq with ⟨r1, r2⟩
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hleft.1.1, ne_of_lt hleft.2⟩
          · simp only [incEnd_append_singleton, not_lt.mpr (le_of_lt hleft.2), ↓reduceIte,
              hleft.1.2.1, r1]
          · simp only [decEnd_append_singleton, hleft.2, ↓reduceIte, hleft.1.2.2, hv.2.2, ← r2]
            omega
        · exact hleft.elim
      · split_ifs at hright with heq
        · rcases Prod.mk.inj heq with ⟨r1, r2⟩
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hright.1.1, ne_of_gt hright.2⟩
          · simp only [incEnd_append_singleton, hright.2, ↓reduceIte, hright.1.2.1, hv.2.1, ← r1]
            omega
          · simp only [decEnd_append_singleton, not_lt.mpr (le_of_lt hright.2), ↓reduceIte,
              hright.1.2.2, r2]
        · exact hright.elim
    · simp only [h1, ↓reduceIte] at hu
      by_cases h2 : p.1 ≤ fg.1 ∧ fg.2 ≤ p.2
      · simp only [h2, and_self, ↓reduceIte] at hu
        split_ifs at hu with heq
        · rcases Prod.mk.inj heq with ⟨r1, r2⟩
          have huv : u < v := fiber_order_of_ne hu hv h1 h2.1 h2.2
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hu.1, ne_of_lt huv⟩
          · simp only [incEnd_append_singleton, not_lt.mpr (le_of_lt huv), ↓reduceIte,
              hu.2.1, r1]
          · simp only [decEnd_append_singleton, huv, ↓reduceIte, hu.2.2, hv.2.2, r2]
        · exact hu.elim
      · simp only [h2, ↓reduceIte] at hu
        split_ifs at hu with heq
        · rcases Prod.mk.inj heq with ⟨r1, r2⟩
          have hvu : v < u := by
            by_contra hle
            have huv : u < v := lt_of_le_of_ne (le_of_not_gt hle) (fun heq' => by
              subst heq'
              exact h1 (Prod.ext (hu.2.1.symm.trans hv.2.1) (hu.2.2.symm.trans hv.2.2)))
            exact h2 ((fiber_lt_iff hu hv h1).mp huv)
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hu.1, ne_of_gt hvu⟩
          · simp only [incEnd_append_singleton, hvu, ↓reduceIte, hu.2.1, hv.2.1, r1]
          · simp only [decEnd_append_singleton, not_lt.mpr (le_of_lt hvu), ↓reduceIte,
              hu.2.2, r2]
        · exact hu.elim

/-- One-step bisimulation transition: any live move `v₁ ∈ Fiber r₁ f₀ g₀` on `α₁` is matched by
a move `v₂ ∈ Fiber r₂ f₀ g₀` on `α₂` preserving `Base1Equiv a d`. -/
theorem base1Equiv_step {a d : ℕ} {α₁ α₂ : Type*}
    [LinearOrder α₁] [Finite α₁] [LinearOrder α₂] [Finite α₂]
    {r₁ : List α₁} {r₂ : List α₂} (heq : Base1Equiv a d r₁ r₂)
    {f₀ g₀ : ℕ} (hf₀ : f₀ + 1 < a) (hg₀ : g₀ + 1 < d)
    {v₁ : α₁} (hv₁ : v₁ ∈ Fiber r₁ f₀ g₀) :
    ∃ v₂ : α₂, v₂ ∈ Fiber r₂ f₀ g₀ ∧ Base1Equiv a d (r₁ ++ [v₁]) (r₂ ++ [v₂]) := by
  set cL := cap1 a d f₀ (g₀ + 1)
  set cR := cap1 a d (f₀ + 1) g₀
  have hrec : cap1 a d f₀ g₀ = cL + cR + 1 := by
    have h := cap1_recurrence hf₀ hg₀
    dsimp only [cL, cR]; omega
  have hmin0 : min (Fiber r₁ f₀ g₀).ncard (cL + cR + 1) =
      min (Fiber r₂ f₀ g₀).ncard (cL + cR + 1) := by
    rw [← hrec]; exact heq f₀ g₀
  have hfin₁ : (Fiber r₁ f₀ g₀).Finite := Set.toFinite _
  have hfin₂ : (Fiber r₂ f₀ g₀).Finite := Set.toFinite _
  have hsum₁ := finite_split_card hfin₁ hv₁
  set i₁ := {u ∈ Fiber r₁ f₀ g₀ | u < v₁}.ncard
  set j₁ := {u ∈ Fiber r₁ f₀ g₀ | v₁ < u}.ncard
  have hex_idx : ∃ idx₂ < (Fiber r₂ f₀ g₀).ncard,
      min idx₂ cL = min i₁ cL ∧
      min ((Fiber r₂ f₀ g₀).ncard - 1 - idx₂) cR = min j₁ cR := by
    by_cases hlt : (Fiber r₁ f₀ g₀).ncard < cL + cR + 1
    · have hcard_eq : (Fiber r₂ f₀ g₀).ncard = (Fiber r₁ f₀ g₀).ncard := by omega
      exact ⟨i₁, by omega, rfl, by congr 1; omega⟩
    · have hge₂ : cL + cR + 1 ≤ (Fiber r₂ f₀ g₀).ncard := by omega
      by_cases hi : i₁ < cL
      · exact ⟨i₁, by omega, rfl, by omega⟩
      · by_cases hj : j₁ < cR
        · exact ⟨(Fiber r₂ f₀ g₀).ncard - 1 - j₁, by omega, by omega, by omega⟩
        · exact ⟨cL, by omega, by omega, by omega⟩
  rcases hex_idx with ⟨idx₂, hidx₂, hmatchL, hmatchR⟩
  obtain ⟨v₂, hv₂, hlt₂, hgt₂⟩ := exists_ith_of_finite hfin₂ hidx₂
  refine ⟨v₂, hv₂, ?_⟩
  intro f' g'
  let fg : ℕ × ℕ := (f₀, g₀)
  let fg' : ℕ × ℕ := (f', g')
  let box : Finset (ℕ × ℕ) := Finset.range (f' + 1) ×ˢ Finset.range (g' + 1)
  have hcard₁ : (Fiber (r₁ ++ [v₁]) f' g').ncard =
      ∑ p ∈ box, (base1Contrib r₁ v₁ fg fg' p).ncard := by
    rw [fiber_append_eq_biUnion (fg := fg) hv₁ fg']
    exact ncard_biUnion_finset_pairwise box (base1Contrib r₁ v₁ fg fg') (fun p _ q _ hpq =>
      (fiber_disjoint_ne hpq).mono (base1Contrib_subset_fiber r₁ v₁ fg fg' p)
        (base1Contrib_subset_fiber r₁ v₁ fg fg' q))
  have hcard₂ : (Fiber (r₂ ++ [v₂]) f' g').ncard =
      ∑ p ∈ box, (base1Contrib r₂ v₂ fg fg' p).ncard := by
    rw [fiber_append_eq_biUnion (fg := fg) hv₂ fg']
    exact ncard_biUnion_finset_pairwise box (base1Contrib r₂ v₂ fg fg') (fun p _ q _ hpq =>
      (fiber_disjoint_ne hpq).mono (base1Contrib_subset_fiber r₂ v₂ fg fg' p)
        (base1Contrib_subset_fiber r₂ v₂ fg fg' q))
  rw [hcard₁, hcard₂]
  apply finset_sum_min_eq
  intro p _
  unfold base1Contrib
  by_cases h1 : p = fg
  · simp only [h1, ↓reduceIte]
    by_cases hL : (fg.1, fg.2 + 1) = fg'
    · have hR : (fg.1 + 1, fg.2) ≠ fg' := by
        intro h
        have := hL.trans h.symm
        have := congrArg Prod.fst this
        dsimp only at this
        omega
      simp only [hL, hR, ↓reduceIte, Set.union_empty]
      rcases Prod.mk.inj hL with ⟨rf, rg⟩
      dsimp only [fg, fg'] at rf rg
      rw [← rf, ← rg]
      change min i₁ cL = min {u ∈ Fiber r₂ f₀ g₀ | u < v₂}.ncard cL
      rw [hlt₂, hmatchL]
    · by_cases hR : (fg.1 + 1, fg.2) = fg'
      · simp only [hL, hR, ↓reduceIte, Set.empty_union]
        rcases Prod.mk.inj hR with ⟨rf, rg⟩
        dsimp only [fg, fg'] at rf rg
        rw [← rf, ← rg]
        change min j₁ cR = min {u ∈ Fiber r₂ f₀ g₀ | v₂ < u}.ncard cR
        rw [hgt₂, hmatchR]
      · simp [hL, hR]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p.1 ≤ fg.1 ∧ fg.2 ≤ p.2
    · simp only [h2, and_self, ↓reduceIte]
      by_cases htarget : (p.1, max p.2 (fg.2 + 1)) = fg'
      · simp only [htarget, ↓reduceIte]
        rcases Prod.mk.inj htarget with ⟨rf, rg⟩
        have hcap_le : cap1 a d f' g' ≤ cap1 a d p.1 p.2 :=
          cap1_anti (by omega) (by rw [← rg]; exact le_max_left _ _)
        have hfib := heq p.1 p.2
        omega
      · simp [htarget]
    · simp only [h2, ↓reduceIte]
      by_cases htarget : (max p.1 (fg.1 + 1), p.2) = fg'
      · simp only [htarget, ↓reduceIte]
        rcases Prod.mk.inj htarget with ⟨rf, rg⟩
        have hcap_le : cap1 a d f' g' ≤ cap1 a d p.1 p.2 :=
          cap1_anti (by rw [← rf]; exact le_max_left _ _) (by omega)
        have hfib := heq p.1 p.2
        omega
      · simp [htarget]

private theorem base1Equiv_exists_unused {a d : ℕ} {α₁ α₂ : Type*}
    [LinearOrder α₁] [Finite α₁] [LinearOrder α₂] [Finite α₂]
    {r₁ : List α₁} {r₂ : List α₂} (heq : Base1Equiv a d r₁ r₂)
    (hne : ∃ x₁ : α₁, x₁ ∉ r₁) : ∃ x₂ : α₂, x₂ ∉ r₂ := by
  rcases hne with ⟨x₁, hx₁⟩
  have h1 : (Fiber r₁ (incEnd r₁ x₁) (decEnd r₁ x₁)).Nonempty := ⟨x₁, hx₁, rfl, rfl⟩
  obtain ⟨x₂, hx₂⟩ := (fiber_nonempty_iff_of_base1Equiv heq _ _).mp h1
  exact ⟨x₂, hx₂.1⟩

private theorem base1Equiv_exists_term {a d : ℕ} {α₁ α₂ : Type*}
    [LinearOrder α₁] [Finite α₁] [LinearOrder α₂] [Finite α₂]
    {r₁ : List α₁} {r₂ : List α₂} (heq : Base1Equiv a d r₁ r₂)
    (hnt₁ : ¬ IsTerminal a d r₁) (hnt₂ : ¬ IsTerminal a d r₂)
    (ht : ∃ x₁ : α₁, x₁ ∉ r₁ ∧ IsTerminal a d (r₁ ++ [x₁])) :
    ∃ x₂ : α₂, x₂ ∉ r₂ ∧ IsTerminal a d (r₂ ++ [x₂]) := by
  rcases ht with ⟨x₁, hx₁, hterm₁⟩
  rw [isTerminal_append_singleton_iff hnt₁] at hterm₁
  have h1 : (Fiber r₁ (incEnd r₁ x₁) (decEnd r₁ x₁)).Nonempty := ⟨x₁, hx₁, rfl, rfl⟩
  obtain ⟨x₂, hx₂⟩ := (fiber_nonempty_iff_of_base1Equiv heq _ _).mp h1
  refine ⟨x₂, hx₂.1, (isTerminal_append_singleton_iff hnt₂ x₂).mpr ?_⟩
  rw [hx₂.2.1, hx₂.2.2]
  exact hterm₁

private theorem base1Equiv_normal_step_dir {a d k : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    {α₁ α₂ : Type*} [LinearOrder α₁] [Finite α₁] [LinearOrder α₂] [Finite α₂]
    (ih : ∀ {t₁ : List α₁} {t₂ : List α₂},
      t₁.Nodup → ¬ IsTerminal a d t₁ → t₂.Nodup → ¬ IsTerminal a d t₂ →
      (a - 1) * (d - 1) + 1 - t₁.length ≤ k →
      (a - 1) * (d - 1) + 1 - t₂.length ≤ k →
      Base1Equiv a d t₁ t₂ →
      (NormalWin a d t₁ → NormalWin a d t₂) ∧ (NormalLoss a d t₁ → NormalLoss a d t₂))
    {s₁ : List α₁} {s₂ : List α₂}
    (hnd₁ : s₁.Nodup) (hnt₁ : ¬ IsTerminal a d s₁)
    (hnd₂ : s₂.Nodup) (hnt₂ : ¬ IsTerminal a d s₂)
    (hlen₁ : (a - 1) * (d - 1) + 1 - s₁.length ≤ k + 1)
    (hlen₂ : (a - 1) * (d - 1) + 1 - s₂.length ≤ k + 1)
    (heq : Base1Equiv a d s₁ s₂) :
    (NormalWin a d s₁ → NormalWin a d s₂) ∧ (NormalLoss a d s₁ → NormalLoss a d s₂) := by
  constructor
  · intro hwin₁
    cases hwin₁ with
    | term x₁ hx₁ ht₁ =>
      obtain ⟨x₂, hx₂, ht₂⟩ := base1Equiv_exists_term heq hnt₁ hnt₂ ⟨x₁, hx₁, ht₁⟩
      exact NormalWin.term x₂ hx₂ ht₂
    | step x₁ hx₁ hnt₁' hloss₁ =>
      have hlive : incEnd s₁ x₁ + 1 < a ∧ decEnd s₁ x₁ + 1 < d := by
        rw [isTerminal_append_singleton_iff hnt₁] at hnt₁'
        omega
      obtain ⟨x₂, hx₂_fib, heq'⟩ :=
        base1Equiv_step heq hlive.1 hlive.2 (v₁ := x₁) ⟨hx₁, rfl, rfl⟩
      have hnt₂' : ¬ IsTerminal a d (s₂ ++ [x₂]) := by
        rw [isTerminal_append_singleton_iff hnt₂, hx₂_fib.2.1, hx₂_fib.2.2]
        omega
      have hnd₁' : (s₁ ++ [x₁]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd₁, List.nodup_singleton x₁, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx₁ (h ▸ hy)⟩
      have hnd₂' : (s₂ ++ [x₂]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd₂, List.nodup_singleton x₂, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx₂_fib.1 (h ▸ hy)⟩
      have hlen₁' : (s₁ ++ [x₁]).length ≤ (a - 1) * (d - 1) := by
        by_contra hgt
        exact hnt₁' (erdos_szekeres_run ha hd hnd₁' (by omega))
      have hlen₂' : (s₂ ++ [x₂]).length ≤ (a - 1) * (d - 1) := by
        by_contra hgt
        exact hnt₂' (erdos_szekeres_run ha hd hnd₂' (by omega))
      have hfuel₁ : (a - 1) * (d - 1) + 1 - (s₁ ++ [x₁]).length ≤ k := by
        simp only [List.length_append, List.length_singleton] at hlen₁' ⊢; omega
      have hfuel₂ : (a - 1) * (d - 1) + 1 - (s₂ ++ [x₂]).length ≤ k := by
        simp only [List.length_append, List.length_singleton] at hlen₂' ⊢; omega
      have hloss₂ := (ih hnd₁' hnt₁' hnd₂' hnt₂' hfuel₁ hfuel₂ heq').2 hloss₁
      exact NormalWin.step x₂ hx₂_fib.1 hnt₂' hloss₂
  · intro hloss₁
    cases hloss₁ with
    | mk hne₁ hnt_all₁ hwin_all₁ =>
      have hnt_all₂ : ∀ x₂ : α₂, x₂ ∉ s₂ → ¬ IsTerminal a d (s₂ ++ [x₂]) := by
        intro x₂ hx₂ ht₂
        obtain ⟨x₁, hx₁, ht₁⟩ := base1Equiv_exists_term heq.symm hnt₂ hnt₁ ⟨x₂, hx₂, ht₂⟩
        exact hnt_all₁ x₁ hx₁ ht₁
      refine NormalLoss.mk (base1Equiv_exists_unused heq hne₁) hnt_all₂ (fun x₂ hx₂ => ?_)
      have hnt₂' : ¬ IsTerminal a d (s₂ ++ [x₂]) := hnt_all₂ x₂ hx₂
      have hlive : incEnd s₂ x₂ + 1 < a ∧ decEnd s₂ x₂ + 1 < d := by
        rw [isTerminal_append_singleton_iff hnt₂] at hnt₂'
        omega
      obtain ⟨x₁, hx₁_fib, heq'⟩ :=
        base1Equiv_step heq.symm hlive.1 hlive.2 (v₁ := x₂) ⟨hx₂, rfl, rfl⟩
      have hnt₁' : ¬ IsTerminal a d (s₁ ++ [x₁]) := hnt_all₁ x₁ hx₁_fib.1
      have hnd₁' : (s₁ ++ [x₁]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd₁, List.nodup_singleton x₁, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx₁_fib.1 (h ▸ hy)⟩
      have hnd₂' : (s₂ ++ [x₂]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd₂, List.nodup_singleton x₂, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx₂ (h ▸ hy)⟩
      have hlen₁' : (s₁ ++ [x₁]).length ≤ (a - 1) * (d - 1) := by
        by_contra hgt
        exact hnt₁' (erdos_szekeres_run ha hd hnd₁' (by omega))
      have hlen₂' : (s₂ ++ [x₂]).length ≤ (a - 1) * (d - 1) := by
        by_contra hgt
        exact hnt₂' (erdos_szekeres_run ha hd hnd₂' (by omega))
      have hfuel₁ : (a - 1) * (d - 1) + 1 - (s₁ ++ [x₁]).length ≤ k := by
        simp only [List.length_append, List.length_singleton] at hlen₁' ⊢; omega
      have hfuel₂ : (a - 1) * (d - 1) + 1 - (s₂ ++ [x₂]).length ≤ k := by
        simp only [List.length_append, List.length_singleton] at hlen₂' ⊢; omega
      exact (ih hnd₁' hnt₁' hnd₂' hnt₂' hfuel₁ hfuel₂ heq'.symm).1 (hwin_all₁ x₁ hx₁_fib.1)

/-- **Base-1 normal-play bisimulation theorem** (`1 ≤ a`, `1 ≤ d`): any two non-terminal `Nodup`
rows `r₁ : List α₁` and `r₂ : List α₂` on arbitrary finite linear orders with `Base1Equiv a d r₁ r₂`
have the exact same normal-play winner and loser. -/
theorem base1Equiv_normal_iff {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    {α₁ α₂ : Type*} [LinearOrder α₁] [Finite α₁] [LinearOrder α₂] [Finite α₂]
    {r₁ : List α₁} {r₂ : List α₂}
    (hnd₁ : r₁.Nodup) (hnt₁ : ¬ IsTerminal a d r₁)
    (hnd₂ : r₂.Nodup) (hnt₂ : ¬ IsTerminal a d r₂)
    (heq : Base1Equiv a d r₁ r₂) :
    (NormalWin a d r₁ ↔ NormalWin a d r₂) ∧ (NormalLoss a d r₁ ↔ NormalLoss a d r₂) := by
  suffices hmain : ∀ k : ℕ,
      ∀ {s₁ : List α₁} {s₂ : List α₂},
        s₁.Nodup → ¬ IsTerminal a d s₁ → s₂.Nodup → ¬ IsTerminal a d s₂ →
        (a - 1) * (d - 1) + 1 - s₁.length ≤ k →
        (a - 1) * (d - 1) + 1 - s₂.length ≤ k →
        Base1Equiv a d s₁ s₂ →
        (NormalWin a d s₁ ↔ NormalWin a d s₂) ∧ (NormalLoss a d s₁ ↔ NormalLoss a d s₂) by
    let k := max ((a - 1) * (d - 1) + 1 - r₁.length) ((a - 1) * (d - 1) + 1 - r₂.length)
    exact hmain k hnd₁ hnt₁ hnd₂ hnt₂ (le_max_left _ _) (le_max_right _ _) heq
  intro k
  induction k with
  | zero =>
    intro s₁ _ hnd₁ hnt₁ _ _ hlen₁ _ _
    exact absurd (erdos_szekeres_run ha hd hnd₁ (by omega)) hnt₁
  | succ k ih =>
    intro s₁ s₂ hnd₁ hnt₁ hnd₂ hnt₂ hlen₁ hlen₂ heq
    have h12 := base1Equiv_normal_step_dir ha hd
      (fun h1 h2 h3 h4 h5 h6 he =>
        let r := ih h1 h2 h3 h4 h5 h6 he
        ⟨r.1.mp, r.2.mp⟩)
      hnd₁ hnt₁ hnd₂ hnt₂ hlen₁ hlen₂ heq
    have h21 := base1Equiv_normal_step_dir ha hd
      (fun h1 h2 h3 h4 h5 h6 he =>
        let r := ih h3 h4 h1 h2 h6 h5 he.symm
        ⟨r.1.mpr, r.2.mpr⟩)
      hnd₂ hnt₂ hnd₁ hnt₁ hlen₂ hlen₁ heq.symm
    exact ⟨⟨h12.1, h21.1⟩, ⟨h12.2, h21.2⟩⟩

/-! ### 4. Unconditional Finite-Deck Normal-Play Stabilization at `cap1 a d 0 0` -/

theorem base1Equiv_nil_fin {a d n m : ℕ}
    (hn : cap1 a d 0 0 ≤ n) (hm : cap1 a d 0 0 ≤ m) :
    Base1Equiv a d ([] : List (Fin n)) ([] : List (Fin m)) := by
  intro f g
  by_cases h0 : f = 0 ∧ g = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hfib_n : Fiber ([] : List (Fin n)) 0 0 = Set.univ := by
      ext x; simp [Fiber, incEnd_nil, decEnd_nil]
    have hfib_m : Fiber ([] : List (Fin m)) 0 0 = Set.univ := by
      ext x; simp [Fiber, incEnd_nil, decEnd_nil]
    rw [hfib_n, hfib_m, Set.ncard_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
      Nat.min_eq_right hn, Nat.min_eq_right hm]
  · have hemp_n : Fiber ([] : List (Fin n)) f g = ∅ := by
      ext x
      simp only [Fiber, Set.mem_ofPred_eq, incEnd_nil, decEnd_nil, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨_, h1, h2⟩
      exact h0 ⟨h1.symm, h2.symm⟩
    have hemp_m : Fiber ([] : List (Fin m)) f g = ∅ := by
      ext x
      simp only [Fiber, Set.mem_ofPred_eq, incEnd_nil, decEnd_nil, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨_, h1, h2⟩
      exact h0 ⟨h1.symm, h2.symm⟩
    rw [hemp_n, hemp_m, Set.ncard_empty, Set.ncard_empty]

/-- **Unconditional finite-deck normal-play stabilization**: for any `1 ≤ a`, `1 ≤ d` and any
`n, m ≥ cap1 a d 0 0`, normal play `(a, d)` from the empty row on `Fin n` and `Fin m` have the
exact same outcome. -/
theorem normal_fin_ge_cap1_equiv {a d n m : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hn : cap1 a d 0 0 ≤ n) (hm : cap1 a d 0 0 ≤ m) :
    (NormalWin a d ([] : List (Fin n)) ↔ NormalWin a d ([] : List (Fin m))) ∧
    (NormalLoss a d ([] : List (Fin n)) ↔ NormalLoss a d ([] : List (Fin m))) :=
  base1Equiv_normal_iff ha hd List.nodup_nil (not_isTerminal_nil ha hd)
    List.nodup_nil (not_isTerminal_nil ha hd) (base1Equiv_nil_fin hn hm)

/-- Specialization of `normal_fin_ge_cap1_equiv` to `m = cap1 a d 0 0`: every deck `Fin n`
with `n ≥ cap1 a d 0 0` has the exact same normal-play `(a, d)` outcome as `Fin (cap1 a d 0 0)`. -/
theorem normal_fin_ge_cap1_iff {a d n : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hn : cap1 a d 0 0 ≤ n) :
    (NormalWin a d ([] : List (Fin n)) ↔ NormalWin a d ([] : List (Fin (cap1 a d 0 0)))) ∧
    (NormalLoss a d ([] : List (Fin n)) ↔ NormalLoss a d ([] : List (Fin (cap1 a d 0 0)))) :=
  normal_fin_ge_cap1_equiv ha hd hn le_rfl

/-- **Normal `(6, 5)` finite-deck stabilization at `n ≥ 251`**: for every `n ≥ 251`,
normal play `(6, 5)` on `Fin n` has the exact same winner and loser as on `Fin 251`. -/
theorem normal_6_5_fin_ge_251_iff {n : ℕ} (hn : 251 ≤ n) :
    (NormalWin 6 5 ([] : List (Fin n)) ↔ NormalWin 6 5 ([] : List (Fin 251))) ∧
    (NormalLoss 6 5 ([] : List (Fin n)) ↔ NormalLoss 6 5 ([] : List (Fin 251))) :=
  normal_fin_ge_cap1_equiv (a := 6) (d := 5) (n := n) (m := 251) (by omega) (by omega)
    (by rw [cap1_6_5_zero_zero]; omega) (by rw [cap1_6_5_zero_zero])

/-! ### 5. Base-1 `BlockPos` Realization (Analogue of `Matches` / `matches_nil_fin_ge`) -/

/-- Base-1 `BlockPos` matching invariant for normal play `(a, d)` without immediate winning moves:
`pos` is sorted, all keys are live, every unused card is live, and every live fiber `(f, g)`
matches `lookupBlock pos (f, g)` under `SizeMatches (cap1 a d f g)`. -/
def MatchesBase1 {α : Type*} [LinearOrder α] (a d : ℕ) (r : List α) (pos : BlockPos) : Prop :=
  SortedKeys pos ∧
  (∀ b ∈ pos, b.1.1 + 1 < a ∧ b.1.2 + 1 < d) ∧
  (∀ u : α, u ∉ r → incEnd r u + 1 < a ∧ decEnd r u + 1 < d) ∧
  (∀ f g, f + 1 < a → g + 1 < d →
    SizeMatches (cap1 a d f g) (Fiber r f g) (lookupBlock pos (f, g)))

private theorem false_of_finite_unbounded_below {α : Type*} [LinearOrder α] [Finite α]
    (b₀ : α) {S : Set α} (hnb : ∀ b : α, ∃ x ∈ S, x < b) : False := by
  obtain ⟨x₀, hx₀, _⟩ := hnb b₀
  obtain ⟨m, hm⟩ := finite_bddBelow_of_nonempty (Set.toFinite S) ⟨x₀, hx₀⟩
  obtain ⟨x, hxS, hxm⟩ := hnb m
  exact not_le.mpr hxm (hm x hxS)

private theorem false_of_finite_unbounded_above {α : Type*} [LinearOrder α] [Finite α]
    (b₀ : α) {S : Set α} (hna : ∀ B : α, ∃ x ∈ S, B < x) : False := by
  obtain ⟨x₀, hx₀, _⟩ := hna b₀
  obtain ⟨M, hM⟩ := finite_bddAbove_of_nonempty (Set.toFinite S) ⟨x₀, hx₀⟩
  obtain ⟨x, hxS, hMx⟩ := hna M
  exact not_le.mpr hMx (hM x hxS)

theorem base1Equiv_of_matchesBase1 {a d : ℕ} {α₁ α₂ : Type*}
    [LinearOrder α₁] [Finite α₁] [LinearOrder α₂] [Finite α₂]
    {r₁ : List α₁} {r₂ : List α₂} {pos : BlockPos}
    (hm₁ : MatchesBase1 a d r₁ pos) (hm₂ : MatchesBase1 a d r₂ pos) :
    Base1Equiv a d r₁ r₂ := by
  intro f g
  by_cases hlive : f + 1 < a ∧ g + 1 < d
  · have hsm₁ := hm₁.2.2.2 f g hlive.1 hlive.2
    have hsm₂ := hm₂.2.2.2 f g hlive.1 hlive.2
    cases hlook : lookupBlock pos (f, g) with
    | none =>
      rw [hlook] at hsm₁ hsm₂
      cases hsm₁ with
      | none he₁ =>
        cases hsm₂ with
        | none he₂ => rw [he₁, he₂, Set.ncard_empty, Set.ncard_empty]
    | some sz =>
      rw [hlook] at hsm₁ hsm₂
      cases hsm₁ with
      | fin m _ _ _ hcard₁ =>
        cases hsm₂ with
        | fin _ _ _ _ hcard₂ => rw [hcard₁, hcard₂]
      | lowInf _ hnb₁ _ =>
        cases hsm₂ with
        | lowInf _ hnb₂ _ =>
          have hemp₁ : Fiber r₁ f g = ∅ := by
            ext x
            exact (false_of_finite_unbounded_below x hnb₁).elim
          have hemp₂ : Fiber r₂ f g = ∅ := by
            ext x
            exact (false_of_finite_unbounded_below x hnb₂).elim
          rw [hemp₁, hemp₂, Set.ncard_empty, Set.ncard_empty]
      | highInf _ _ hna₁ =>
        cases hsm₂ with
        | highInf _ _ hna₂ =>
          have hemp₁ : Fiber r₁ f g = ∅ := by
            ext x
            exact (false_of_finite_unbounded_above x hna₁).elim
          have hemp₂ : Fiber r₂ f g = ∅ := by
            ext x
            exact (false_of_finite_unbounded_above x hna₂).elim
          rw [hemp₁, hemp₂, Set.ncard_empty, Set.ncard_empty]
      | bothInf _ hnb₁ _ =>
        cases hsm₂ with
        | bothInf _ hnb₂ _ =>
          have hemp₁ : Fiber r₁ f g = ∅ := by
            ext x
            exact (false_of_finite_unbounded_below x hnb₁).elim
          have hemp₂ : Fiber r₂ f g = ∅ := by
            ext x
            exact (false_of_finite_unbounded_below x hnb₂).elim
          rw [hemp₁, hemp₂, Set.ncard_empty, Set.ncard_empty]
  · have hemp₁ : Fiber r₁ f g = ∅ := by
      ext u; simp only [Set.mem_empty_iff_false, iff_false]
      intro hu
      have := hm₁.2.2.1 u hu.1
      rw [hu.2.1, hu.2.2] at this
      exact hlive this
    have hemp₂ : Fiber r₂ f g = ∅ := by
      ext u; simp only [Set.mem_empty_iff_false, iff_false]
      intro hu
      have := hm₂.2.2.1 u hu.1
      rw [hu.2.1, hu.2.2] at this
      exact hlive this
    rw [hemp₁, hemp₂, Set.ncard_empty, Set.ncard_empty]

/-- Normal-play outcome equivalence (`1 ≤ a`, `1 ≤ d`) for any two non-terminal `Nodup`
finite-deck rows matching the same base-1 `BlockPos`. -/
theorem matchesBase1_normal_iff {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    {α₁ α₂ : Type*} [LinearOrder α₁] [Finite α₁] [LinearOrder α₂] [Finite α₂]
    {r₁ : List α₁} {r₂ : List α₂} {pos : BlockPos}
    (hnd₁ : r₁.Nodup) (hnt₁ : ¬ IsTerminal a d r₁)
    (hnd₂ : r₂.Nodup) (hnt₂ : ¬ IsTerminal a d r₂)
    (hm₁ : MatchesBase1 a d r₁ pos) (hm₂ : MatchesBase1 a d r₂ pos) :
    (NormalWin a d r₁ ↔ NormalWin a d r₂) ∧ (NormalLoss a d r₁ ↔ NormalLoss a d r₂) :=
  base1Equiv_normal_iff ha hd hnd₁ hnt₁ hnd₂ hnt₂ (base1Equiv_of_matchesBase1 hm₁ hm₂)

/-- Initial empty-row base-1 realization on any finite deck `Fin n` (`2 ≤ a`, `2 ≤ d`, `1 ≤ n`). -/
theorem matchesBase1_nil_fin {a d n : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    MatchesBase1 a d ([] : List (Fin n)) [((0, 0), .fin (min n (cap1 a d 0 0)))] := by
  refine ⟨by simp [SortedKeys], fun b hb => by
    simp only [List.mem_singleton] at hb; subst hb; dsimp only; omega, ?_, ?_⟩
  · intro u _; rw [incEnd_nil, decEnd_nil]; omega
  · intro f g hf hg
    by_cases h0 : f = 0 ∧ g = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [lookupBlock, beq_self_eq_true, ↓reduceIte]
      have hc : 1 ≤ cap1 a d 0 0 := cap1_pos a d 0 0
      have hfib : Fiber ([] : List (Fin n)) 0 0 = Set.univ := by
        ext x; simp [Fiber, incEnd_nil, decEnd_nil]
      rw [hfib]
      refine SizeMatches.fin (min n (cap1 a d 0 0)) (by omega) (Nat.min_le_right _ _)
        (Set.toFinite _) ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    · have hne : (0, 0) ≠ (f, g) := fun h => h0 (by
        rcases Prod.mk.inj h with ⟨r1, r2⟩; exact ⟨r1.symm, r2.symm⟩)
      simp only [lookupBlock, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.none ?_
      ext x
      simp only [Fiber, Set.mem_ofPred_eq, incEnd_nil, decEnd_nil, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨_, h1, h2⟩
      exact h0 ⟨h1.symm, h2.symm⟩

/-- Base-1 normal-play analogue of `matches_nil_fin_ge`: for `2 ≤ a`, `2 ≤ d`, and every
`n ≥ cap1 a d 0 0`, the empty row on `Fin n` realizes the stabilized root block `[((0, 0), .fin (cap1 a d 0 0))]`. -/
theorem matchesBase1_nil_fin_ge {a d n : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (hn : cap1 a d 0 0 ≤ n) :
    MatchesBase1 a d ([] : List (Fin n)) [((0, 0), .fin (cap1 a d 0 0))] := by
  have hc : 1 ≤ cap1 a d 0 0 := cap1_pos a d 0 0
  have hm := matchesBase1_nil_fin (a := a) (d := d) (n := n) ha hd (by omega)
  rwa [Nat.min_eq_right hn] at hm

end RunGameZ
