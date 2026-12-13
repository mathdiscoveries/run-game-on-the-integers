/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.Defs

import Mathlib.Tactic

/-!
# Dense-Order Block Abstraction and Misère `(5, 4)` / Normal `(6, 5)` on `ℚ`

On any nonempty dense linear order without endpoints (in particular `ℚ`), every
nonempty label fiber `Fiber r f g = {v ∉ r | incEnd r v = f ∧ decEnd r v = g}`
contains elements strictly below and strictly above any of its members. Hence the
entire misère game state reduces faithfully to the finite sorted list `DensePos`
of nonempty live labels `(f, g)` (`f + 1 < a ∧ g + 1 < d`).

Proves:
- `fiber_dense_split`: every member of a fiber has smaller and larger siblings in
  the same fiber.
- `matchesQ_append`: exact transition `MatchesQ a d r L → v ∈ Fiber r f g → f + 1 < a → g + 1 < d → MatchesQ a d (r ++ [v]) (stepQ a d L (f, g))`.
- `denseCert_sound_win`, `denseCert_sound_loss`: pure-kernel soundness of a
  verified P/N strategy DAG certificate.
- `misere_5_4_Q_first_wins : MisereWin 5 4 ([] : List ℚ)` (via 20-node certificate
  `certQ_5_4`, verified by kernel `decide` — zero `native_decide`).
- `normal_6_5_Q_first_wins : NormalWin 6 5 ([] : List ℚ)` (immediate corollary of
  Lemma S `normal_iff_misere_nil`).
-/

@[expose] public section

namespace RunGameZ

section FiberDef

variable {α : Type*} [LinearOrder α]

/-- The fiber of unused cards with label `(f, g)` after row `r`. -/
def Fiber (r : List α) (f g : ℕ) : Set α :=
  { v : α | v ∉ r ∧ incEnd r v = f ∧ decEnd r v = g }

theorem fiber_order_of_ne {r : List α} {f₁ g₁ f₂ g₂ : ℕ} {u v : α}
    (hu : u ∈ Fiber r f₁ g₁) (hv : v ∈ Fiber r f₂ g₂)
    (hne : (f₁, g₁) ≠ (f₂, g₂)) (hf : f₁ ≤ f₂) (hg : g₂ ≤ g₁) : u < v := by
  by_contra hle
  have hvu : v ≤ u := le_of_not_gt hle
  have hf' : f₂ ≤ f₁ := by
    have := incEnd_mono_card (r := r) hvu
    rw [hv.2.1, hu.2.1] at this; exact this
  have hg' : g₁ ≤ g₂ := by
    have := decEnd_anti_card (r := r) hvu
    rw [hv.2.2, hu.2.2] at this; exact this
  apply hne
  exact Prod.ext (le_antisymm hf hf') (le_antisymm hg' hg)

theorem fiber_lt_iff {r : List α} {f₁ g₁ f₂ g₂ : ℕ} {u v : α}
    (hu : u ∈ Fiber r f₁ g₁) (hv : v ∈ Fiber r f₂ g₂) (hne : (f₁, g₁) ≠ (f₂, g₂)) :
    u < v ↔ f₁ ≤ f₂ ∧ g₂ ≤ g₁ := by
  constructor
  · intro hlt
    have hf : f₁ ≤ f₂ := by
      have := incEnd_mono_card (r := r) (le_of_lt hlt)
      rw [hu.2.1, hv.2.1] at this; exact this
    have hg : g₂ ≤ g₁ := by
      have := decEnd_anti_card (r := r) (le_of_lt hlt)
      rw [hu.2.2, hv.2.2] at this; exact this
    exact ⟨hf, hg⟩
  · rintro ⟨hf, hg⟩
    exact fiber_order_of_ne hu hv hne hf hg

end FiberDef

/-! ### Executable Dense-Deck Block State & Certificate Checker -/

/-- Canonical sorted list of nonempty live labels `(f, g)` on a dense deck. -/
abbrev DensePos := List (ℕ × ℕ)

/-- Strict canonical label order: increasing in `f`, decreasing in `g`. -/
def labelLt (p q : ℕ × ℕ) : Bool :=
  p.1 < q.1 || (p.1 == q.1 && q.2 < p.2)

/-- Insert a label into a sorted deduplicated `DensePos`. -/
def insertLabel (p : ℕ × ℕ) : DensePos → DensePos
  | [] => [p]
  | q :: qs =>
    if p == q then q :: qs
    else if labelLt p q then p :: q :: qs
    else q :: insertLabel p qs

theorem mem_insertLabel_iff (p x : ℕ × ℕ) (L : DensePos) :
    x ∈ insertLabel p L ↔ x = p ∨ x ∈ L := by
  induction L with
  | nil => simp [insertLabel]
  | cons q qs ih =>
    simp only [insertLabel]
    split_ifs with h1 h2
    · have hpq : p = q := eq_of_beq h1
      subst hpq
      simp only [List.mem_cons]
      tauto
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]
      tauto

/-- Insert `(f, g)` if it is live (`f + 1 < a ∧ g + 1 < d`). -/
def insertLive (a d : ℕ) (p : ℕ × ℕ) (L : DensePos) : DensePos :=
  if p.1 + 1 < a && p.2 + 1 < d then insertLabel p L else L

theorem mem_insertLive_iff (a d : ℕ) (p x : ℕ × ℕ) (L : DensePos) :
    x ∈ insertLive a d p L ↔ (x = p ∧ p.1 + 1 < a ∧ p.2 + 1 < d) ∨ x ∈ L := by
  unfold insertLive
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [mem_insertLabel_iff]
    constructor
    · rintro (rfl | hx)
      · exact Or.inl ⟨rfl, h.1, h.2⟩
      · exact Or.inr hx
    · rintro (⟨rfl, _, _⟩ | hx)
      · exact Or.inl rfl
      · exact Or.inr hx
  · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
    constructor
    · exact Or.inr
    · rintro (⟨rfl, h1, h2⟩ | hx)
      · exact (h h1 h2).elim
      · exact hx

/-- One-step transition on `DensePos` when playing a card in fiber `fg`. -/
def stepQ (a d : ℕ) (L : DensePos) (fg : ℕ × ℕ) : DensePos :=
  L.foldl (fun acc p =>
    if p == fg then
      insertLive a d (fg.1 + 1, fg.2) (insertLive a d (fg.1, fg.2 + 1) acc)
    else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
      insertLive a d (p.1, max p.2 (fg.2 + 1)) acc
    else
      insertLive a d (max p.1 (fg.1 + 1), p.2) acc) []

theorem mem_stepQ_foldl (a d : ℕ) (fg x : ℕ × ℕ) (L acc : DensePos) :
    x ∈ L.foldl (fun acc p =>
      if p == fg then
        insertLive a d (fg.1 + 1, fg.2) (insertLive a d (fg.1, fg.2 + 1) acc)
      else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
        insertLive a d (p.1, max p.2 (fg.2 + 1)) acc
      else
        insertLive a d (max p.1 (fg.1 + 1), p.2) acc) acc ↔
    x ∈ acc ∨
    ∃ p ∈ L,
      (p = fg ∧ ((x = (fg.1, fg.2 + 1) ∧ fg.1 + 1 < a ∧ fg.2 + 2 < d) ∨
                 (x = (fg.1 + 1, fg.2) ∧ fg.1 + 2 < a ∧ fg.2 + 1 < d))) ∨
      (p ≠ fg ∧ p.1 ≤ fg.1 ∧ fg.2 ≤ p.2 ∧
        x = (p.1, max p.2 (fg.2 + 1)) ∧ p.1 + 1 < a ∧ max p.2 (fg.2 + 1) + 1 < d) ∨
      (p ≠ fg ∧ ¬ (p.1 ≤ fg.1 ∧ fg.2 ≤ p.2) ∧
        x = (max p.1 (fg.1 + 1), p.2) ∧ max p.1 (fg.1 + 1) + 1 < a ∧ p.2 + 1 < d) := by
  induction L generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    split_ifs with h1 h2
    · have hp : p = fg := eq_of_beq h1
      subst hp
      rw [mem_insertLive_iff, mem_insertLive_iff]
      constructor
      · rintro ((⟨rfl, h1a, h1d⟩ | ⟨rfl, h2a, h2d⟩ | hx) | ⟨q, hq, hcond⟩)
        · exact Or.inr ⟨p, Or.inl rfl, Or.inl ⟨rfl, Or.inr ⟨rfl, by omega, h1d⟩⟩⟩
        · exact Or.inr ⟨p, Or.inl rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, h2a, by omega⟩⟩⟩
        · exact Or.inl hx
        · exact Or.inr ⟨q, Or.inr hq, hcond⟩
      · rintro (hx | ⟨q, rfl | hq, hcond⟩)
        · exact Or.inl (Or.inr (Or.inr hx))
        · rcases hcond with ⟨_, (⟨rfl, h1a, h1d⟩ | ⟨rfl, h2a, h2d⟩)⟩ | ⟨hne, _⟩ | ⟨hne, _⟩
          · exact Or.inl (Or.inr (Or.inl ⟨rfl, h1a, by omega⟩))
          · exact Or.inl (Or.inl ⟨rfl, by omega, h2d⟩)
          · exact absurd rfl hne
          · exact absurd rfl hne
        · exact Or.inr ⟨q, hq, hcond⟩
    · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rw [mem_insertLive_iff]
      constructor
      · rintro ((⟨rfl, ha, hd⟩ | hx) | ⟨q, hq, hcond⟩)
        · exact Or.inr ⟨p, Or.inl rfl, Or.inr (Or.inl ⟨hne, h2.1, h2.2, rfl, ha, hd⟩)⟩
        · exact Or.inl hx
        · exact Or.inr ⟨q, Or.inr hq, hcond⟩
      · rintro (hx | ⟨q, rfl | hq, hcond⟩)
        · exact Or.inl (Or.inr hx)
        · rcases hcond with ⟨heq, _⟩ | ⟨_, _, _, rfl, ha, hd⟩ | ⟨_, hnot, _⟩
          · exact absurd heq hne
          · exact Or.inl (Or.inl ⟨rfl, ha, hd⟩)
          · exact absurd h2 hnot
        · exact Or.inr ⟨q, hq, hcond⟩
    · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h2
      have hnot : ¬ (p.1 ≤ fg.1 ∧ fg.2 ≤ p.2) := fun ⟨a1, a2⟩ => h2 a1 a2
      rw [mem_insertLive_iff]
      constructor
      · rintro ((⟨rfl, ha, hd⟩ | hx) | ⟨q, hq, hcond⟩)
        · exact Or.inr ⟨p, Or.inl rfl, Or.inr (Or.inr ⟨hne, hnot, rfl, ha, hd⟩)⟩
        · exact Or.inl hx
        · exact Or.inr ⟨q, Or.inr hq, hcond⟩
      · rintro (hx | ⟨q, rfl | hq, hcond⟩)
        · exact Or.inl (Or.inr hx)
        · rcases hcond with ⟨heq, _⟩ | ⟨_, a1, a2, _⟩ | ⟨_, _, rfl, ha, hd⟩
          · exact absurd heq hne
          · exact absurd ⟨a1, a2⟩ hnot
          · exact Or.inl (Or.inl ⟨rfl, ha, hd⟩)
        · exact Or.inr ⟨q, hq, hcond⟩

/-! ### Dense-Order Bisimulation -/

section DenseOrder

variable {α : Type*} [LinearOrder α] [Nonempty α] [NoMinOrder α] [NoMaxOrder α] [DenselyOrdered α]

omit [Nonempty α] [NoMaxOrder α] in
theorem exists_between_list_lt (r : List α) (v : α) :
    ∃ u : α, u < v ∧ ∀ w ∈ r, w < v → w < u := by
  induction r with
  | nil =>
    obtain ⟨u, hu⟩ := exists_lt v
    exact ⟨u, hu, by simp⟩
  | cons a t ih =>
    rcases ih with ⟨u, huv, hu⟩
    by_cases hav : a < v
    · obtain ⟨u', hu'1, hu'2⟩ := exists_between (max_lt hav huv)
      refine ⟨u', hu'2, fun w hw hwv => ?_⟩
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact lt_of_le_of_lt (le_max_left _ _) hu'1
      · exact lt_trans (hu w hw hwv) (lt_of_le_of_lt (le_max_right _ _) hu'1)
    · refine ⟨u, huv, fun w hw hwv => ?_⟩
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact absurd hwv hav
      · exact hu w hw hwv

omit [Nonempty α] [NoMinOrder α] in
theorem exists_between_list_gt (r : List α) (v : α) :
    ∃ u : α, v < u ∧ ∀ w ∈ r, v < w → u < w := by
  induction r with
  | nil =>
    obtain ⟨u, hu⟩ := exists_gt v
    exact ⟨u, hu, by simp⟩
  | cons a t ih =>
    rcases ih with ⟨u, hvu, hu⟩
    by_cases hva : v < a
    · obtain ⟨u', hu'1, hu'2⟩ := exists_between (lt_min hva hvu)
      refine ⟨u', hu'1, fun w hw hvw => ?_⟩
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact lt_of_lt_of_le hu'2 (min_le_left _ _)
      · exact lt_trans (lt_of_lt_of_le hu'2 (min_le_right _ _)) (hu w hw hvw)
    · refine ⟨u, hvu, fun w hw hvw => ?_⟩
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact absurd hvw hva
      · exact hu w hw hvw

omit [Nonempty α] in
/-- On a dense order without endpoints, every card in a fiber has both a strictly smaller
and a strictly larger card in the exact same fiber. -/
theorem fiber_dense_split {r : List α} {f g : ℕ} {v : α} (hv : v ∈ Fiber r f g) :
    (∃ u₁ ∈ Fiber r f g, u₁ < v) ∧ (∃ u₂ ∈ Fiber r f g, v < u₂) := by
  constructor
  · obtain ⟨u, huv, hsep⟩ := exists_between_list_lt r v
    have hu_not_mem : u ∉ r := by
      intro hmem
      exact lt_irrefl u (hsep u hmem huv)
    have hlt_iff : ∀ w ∈ r, w < u ↔ w < v := by
      intro w hw
      exact ⟨fun h => lt_trans h huv, fun h => hsep w hw h⟩
    have hgt_iff : ∀ w ∈ r, u < w ↔ v < w := by
      intro w hw
      constructor
      · intro hwu
        by_contra hle
        have hwv : w < v := lt_of_le_of_ne (not_lt.mp hle) (fun heq => hv.1 (heq ▸ hw))
        exact lt_asymm hwu (hsep w hw hwv)
      · intro hvw; exact lt_trans huv hvw
    have hinc : incEnd r u = incEnd r v := by
      apply le_antisymm (incEnd_mono_card (le_of_lt huv))
      rcases exists_incEnd_witness r v with ⟨sub, hsub, hlen, hpw, hlt⟩
      rw [← hlen]
      exact le_incEnd_of_witness hsub hpw (fun x hx => (hlt_iff x (hsub.subset hx)).mpr (hlt x hx))
    have hdec : decEnd r u = decEnd r v := by
      apply le_antisymm
      · rcases exists_decEnd_witness r u with ⟨sub, hsub, hlen, hpw, hgt⟩
        rw [← hlen]
        exact le_decEnd_of_witness hsub hpw (fun x hx => (hgt_iff x (hsub.subset hx)).mp (hgt x hx))
      · exact decEnd_anti_card (le_of_lt huv)
    exact ⟨u, ⟨hu_not_mem, hinc.trans hv.2.1, hdec.trans hv.2.2⟩, huv⟩
  · obtain ⟨u, hvu, hsep⟩ := exists_between_list_gt r v
    have hu_not_mem : u ∉ r := by
      intro hmem
      exact lt_irrefl u (hsep u hmem hvu)
    have hlt_iff : ∀ w ∈ r, w < u ↔ w < v := by
      intro w hw
      constructor
      · intro hwu
        by_contra hle
        have hvw : v < w := lt_of_le_of_ne (not_lt.mp hle) (fun heq => hv.1 (heq ▸ hw))
        exact lt_asymm hwu (hsep w hw hvw)
      · intro hwv; exact lt_trans hwv hvu
    have hgt_iff : ∀ w ∈ r, u < w ↔ v < w := by
      intro w hw
      exact ⟨fun h => lt_trans hvu h, fun h => hsep w hw h⟩
    have hinc : incEnd r u = incEnd r v := by
      apply le_antisymm
      · rcases exists_incEnd_witness r u with ⟨sub, hsub, hlen, hpw, hlt⟩
        rw [← hlen]
        exact le_incEnd_of_witness hsub hpw (fun x hx => (hlt_iff x (hsub.subset hx)).mp (hlt x hx))
      · exact incEnd_mono_card (le_of_lt hvu)
    have hdec : decEnd r u = decEnd r v := by
      apply le_antisymm (decEnd_anti_card (le_of_lt hvu))
      rcases exists_decEnd_witness r v with ⟨sub, hsub, hlen, hpw, hgt⟩
      rw [← hlen]
      exact le_decEnd_of_witness hsub hpw (fun x hx => (hgt_iff x (hsub.subset hx)).mpr (hgt x hx))
    exact ⟨u, ⟨hu_not_mem, hinc.trans hv.2.1, hdec.trans hv.2.2⟩, hvu⟩

/-- A row `r` matches a `DensePos` `L` if `L` consists of live labels and coincides
with the set of nonempty live fibers of `r`. -/
def MatchesQ (a d : ℕ) (r : List α) (L : DensePos) : Prop :=
  (∀ p ∈ L, p.1 + 1 < a ∧ p.2 + 1 < d) ∧
  (∀ f g, f + 1 < a → g + 1 < d → ((Fiber r f g).Nonempty ↔ (f, g) ∈ L))

omit [NoMinOrder α] [NoMaxOrder α] [DenselyOrdered α] in
theorem matchesQ_nil {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) :
    MatchesQ a d ([] : List α) [(0, 0)] := by
  refine ⟨fun p hp => by simp only [List.mem_singleton] at hp; subst hp; omega, ?_⟩
  intro f g _ _
  simp only [List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨v, _, hf, hg⟩
    rw [incEnd_nil] at hf; rw [decEnd_nil] at hg
    exact ⟨hf.symm, hg.symm⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨v⟩ := ‹Nonempty α›
    exact ⟨v, by simp, incEnd_nil v, decEnd_nil v⟩

omit [Nonempty α] in
/-- Exact dense-deck transition law: playing any card `v ∈ Fiber r f g` with live label
`f + 1 < a` and `g + 1 < d` maps `L` to `stepQ a d L (f, g)`. -/
theorem matchesQ_append {a d : ℕ} {r : List α} {L : DensePos} {f g : ℕ} {v : α}
    (hm : MatchesQ a d r L) (hv : v ∈ Fiber r f g) (hf : f + 1 < a) (hg : g + 1 < d) :
    MatchesQ a d (r ++ [v]) (stepQ a d L (f, g)) := by
  have hfgL : (f, g) ∈ L := (hm.2 f g hf hg).mp ⟨v, hv⟩
  constructor
  · intro x hx
    rw [stepQ, mem_stepQ_foldl] at hx
    rcases hx with hnil | ⟨p, _, hcond⟩
    · simp at hnil
    · rcases hcond with ⟨_, (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)⟩ |
          ⟨_, _, _, rfl, h1, h2⟩ | ⟨_, _, rfl, h1, h2⟩
      · exact ⟨h1, by omega⟩
      · exact ⟨by omega, h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
  · intro f' g' hf' hg'
    rw [stepQ, mem_stepQ_foldl]
    simp only [List.not_mem_nil, false_or]
    constructor
    · rintro ⟨u, hu_not, hinc', hdec'⟩
      have hu_r : u ∉ r := fun h => hu_not (List.mem_append_left [v] h)
      have huv_ne : u ≠ v := fun h => hu_not (List.mem_append_right r (by simp [h]))
      let f₂ := incEnd r u
      let g₂ := decEnd r u
      have hu_fib : u ∈ Fiber r f₂ g₂ := ⟨hu_r, rfl, rfl⟩
      rw [incEnd_append_singleton, hv.2.1] at hinc'
      rw [decEnd_append_singleton, hv.2.2] at hdec'
      rcases lt_or_gt_of_ne huv_ne with huv | hvu
      · simp only [not_lt.mpr (le_of_lt huv), ↓reduceIte] at hinc'
        simp only [huv, ↓reduceIte] at hdec'
        have hf₂ : f₂ + 1 < a := by change incEnd r u + 1 < a; omega
        have hg₂ : g₂ + 1 < d := by
          have : g₂ ≤ max (decEnd r u) (g + 1) := le_max_left _ _
          omega
        have hpL : (f₂, g₂) ∈ L := (hm.2 f₂ g₂ hf₂ hg₂).mp ⟨u, hu_fib⟩
        refine ⟨(f₂, g₂), hpL, ?_⟩
        by_cases heq : (f₂, g₂) = (f, g)
        · left
          rcases Prod.mk.inj heq with ⟨hf_eq, hg_eq⟩
          refine ⟨heq, Or.inl ⟨?_, hf, ?_⟩⟩
          · ext
            · dsimp; omega
            · dsimp; change max g₂ (g + 1) = g' at hdec'; omega
          · change max g₂ (g + 1) = g' at hdec'; omega
        · right; left
          have hord := (fiber_lt_iff hu_fib hv heq).mp huv
          refine ⟨heq, hord.1, hord.2, ?_, hf₂, ?_⟩
          · ext
            · exact hinc'.symm
            · exact hdec'.symm
          · rw [hdec']; exact hg'
      · simp only [hvu, ↓reduceIte] at hinc'
        simp only [not_lt.mpr (le_of_lt hvu), ↓reduceIte] at hdec'
        have hf₂ : f₂ + 1 < a := by
          have : f₂ ≤ max (incEnd r u) (f + 1) := le_max_left _ _
          omega
        have hg₂ : g₂ + 1 < d := by change decEnd r u + 1 < d; omega
        have hpL : (f₂, g₂) ∈ L := (hm.2 f₂ g₂ hf₂ hg₂).mp ⟨u, hu_fib⟩
        refine ⟨(f₂, g₂), hpL, ?_⟩
        by_cases heq : (f₂, g₂) = (f, g)
        · left
          rcases Prod.mk.inj heq with ⟨hf_eq, hg_eq⟩
          refine ⟨heq, Or.inr ⟨?_, ?_, hg⟩⟩
          · ext
            · dsimp; change max f₂ (f + 1) = f' at hinc'; omega
            · dsimp; omega
          · change max f₂ (f + 1) = f' at hinc'; omega
        · right; right
          have hord := (fiber_lt_iff hv hu_fib (Ne.symm heq)).mp hvu
          have hnot : ¬ (f₂ ≤ f ∧ g ≤ g₂) := fun ⟨h1, h2⟩ =>
            heq (Prod.ext (le_antisymm h1 hord.1) (le_antisymm hord.2 h2))
          refine ⟨heq, hnot, ?_, ?_, hg₂⟩
          · ext
            · exact hinc'.symm
            · exact hdec'.symm
          · rw [hinc']; exact hf'
    · rintro ⟨⟨f₂, g₂⟩, hpL, hcond⟩
      have hlive := hm.1 (f₂, g₂) hpL
      rcases hcond with ⟨heq, (⟨hxy, _, _⟩ | ⟨hxy, _, _⟩)⟩ |
          ⟨hne, hf_le, hg_le, hxy, _, _⟩ | ⟨hne, hnot, hxy, _, _⟩
      · rcases Prod.mk.inj hxy with ⟨rf, rg⟩
        subst rf; subst rg
        obtain ⟨u, hu, huv⟩ := (fiber_dense_split hv).1
        refine ⟨u, ?_, ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hu.1, ne_of_lt huv⟩
        · simp only [incEnd_append_singleton, not_lt.mpr (le_of_lt huv), ↓reduceIte, hu.2.1]
        · simp only [decEnd_append_singleton, huv, ↓reduceIte, hu.2.2, hv.2.2]
          omega
      · rcases Prod.mk.inj hxy with ⟨rf, rg⟩
        subst rf; subst rg
        obtain ⟨u, hu, hvu⟩ := (fiber_dense_split hv).2
        refine ⟨u, ?_, ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hu.1, ne_of_gt hvu⟩
        · simp only [incEnd_append_singleton, hvu, ↓reduceIte, hu.2.1, hv.2.1]
          omega
        · simp only [decEnd_append_singleton, not_lt.mpr (le_of_lt hvu), ↓reduceIte, hu.2.2]
      · obtain ⟨u, hu⟩ := (hm.2 f₂ g₂ hlive.1 hlive.2).mpr hpL
        have huv : u < v := fiber_order_of_ne hu hv hne hf_le hg_le
        rcases Prod.mk.inj hxy with ⟨rf, rg⟩
        refine ⟨u, ?_, ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hu.1, ne_of_lt huv⟩
        · simp only [incEnd_append_singleton, not_lt.mpr (le_of_lt huv), ↓reduceIte, hu.2.1, rf]
        · simp only [decEnd_append_singleton, huv, ↓reduceIte, hu.2.2, hv.2.2, rg]
      · obtain ⟨u, hu⟩ := (hm.2 f₂ g₂ hlive.1 hlive.2).mpr hpL
        have hvu : v < u := by
          by_contra hle
          have huv : u < v := lt_of_le_of_ne (le_of_not_gt hle) (fun heq => by
            subst heq; exact hne (Prod.ext (hu.2.1.symm.trans hv.2.1) (hu.2.2.symm.trans hv.2.2)))
          exact hnot ((fiber_lt_iff hu hv hne).mp huv)
        rcases Prod.mk.inj hxy with ⟨rf, rg⟩
        refine ⟨u, ?_, ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hu.1, ne_of_gt hvu⟩
        · simp only [incEnd_append_singleton, hvu, ↓reduceIte, hu.2.1, hv.2.1, rf]
        · simp only [decEnd_append_singleton, not_lt.mpr (le_of_lt hvu), ↓reduceIte, hu.2.2, rg]

/-! ### Verified Dense Strategy DAG Certificate -/

/-- A winning-strategy DAG certificate on `DensePos`.
- `pNodes`: list of P-positions, each paired with N-node indices for all moves `fg ∈ pos`.
- `nNodes`: list of N-positions, each paired with a winning move `fg ∈ pos` and target P-node index. -/
structure DenseCert where
  pNodes : Array (DensePos × List Nat)
  nNodes : Array (DensePos × (ℕ × ℕ) × Nat)

def checkDensePEdges (a d : ℕ) (nNodes : Array (DensePos × (ℕ × ℕ) × Nat))
    (pos : DensePos) : List (ℕ × ℕ) → List Nat → Bool
  | [], [] => true
  | fg :: fgs, idx :: idxs =>
    match nNodes[idx]? with
    | some (npos, _, _) =>
      (stepQ a d pos fg == npos) && checkDensePEdges a d nNodes pos fgs idxs
    | none => false
  | _, _ => false

def checkDenseCert (a d : ℕ) (cert : DenseCert) : Bool :=
  cert.pNodes.toList.all (fun (pos, idxs) =>
    checkDensePEdges a d cert.nNodes pos pos idxs) &&
  cert.nNodes.toList.all (fun (pos, fg, targetP) =>
    pos.contains fg &&
    match cert.pNodes[targetP]? with
    | some (ppos, _) => stepQ a d pos fg == ppos
    | none => false)

private theorem checkDensePEdges_spec {a d : ℕ} {nNodes : Array (DensePos × (ℕ × ℕ) × Nat)}
    {pos : DensePos} {fgs : List (ℕ × ℕ)} {idxs : List Nat}
    (h : checkDensePEdges a d nNodes pos fgs idxs = true) {fg : ℕ × ℕ} (hmem : fg ∈ fgs) :
    ∃ (idx : Nat) (t : (ℕ × ℕ) × Nat), nNodes[idx]? = some (stepQ a d pos fg, t) := by
  induction fgs generalizing idxs with
  | nil => simp at hmem
  | cons p ps ih =>
    cases idxs with
    | nil => simp [checkDensePEdges] at h
    | cons i is =>
      simp only [checkDensePEdges] at h
      cases hget : nNodes[i]? with
      | none => simp [hget] at h
      | some entry =>
        rcases entry with ⟨npos, move, tp⟩
        simp only [hget, Bool.and_eq_true, beq_iff_eq] at h
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact ⟨i, (move, tp), by rw [hget, h.1]⟩
        · exact ih h.2 hmem

omit [Nonempty α] in
/-- Pure-kernel soundness of a verified `DenseCert` via Erdős–Szekeres strong induction. -/
theorem denseCert_sound {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {cert : DenseCert}
    (hcert : checkDenseCert a d cert = true) :
    ∀ n : ℕ, ∀ r : List α, r.Nodup → ¬ IsTerminal a d r →
      (a - 1) * (d - 1) + 1 - r.length ≤ n →
      (∀ (i : Nat) (p : DensePos) (e : List Nat),
        cert.pNodes[i]? = some (p, e) → MatchesQ a d r p → MisereLoss a d r) ∧
      (∀ (j : Nat) (q : DensePos) (m : ℕ × ℕ) (t : Nat),
        cert.nNodes[j]? = some (q, m, t) → MatchesQ a d r q → MisereWin a d r) := by
  simp only [checkDenseCert, Bool.and_eq_true, List.all_eq_true] at hcert
  rcases hcert with ⟨hp_all, hn_all⟩
  intro n
  induction n with
  | zero =>
    intro r hnodup hnt hlen
    exact absurd (erdos_szekeres_run ha hd hnodup (by omega)) hnt
  | succ n ih =>
    intro r hnodup hnt hlen
    have hstep_ih : ∀ v : α, v ∉ r → ¬ IsTerminal a d (r ++ [v]) →
        (∀ (i : Nat) (p : DensePos) (e : List Nat), cert.pNodes[i]? = some (p, e) →
          MatchesQ a d (r ++ [v]) p → MisereLoss a d (r ++ [v])) ∧
        (∀ (j : Nat) (q : DensePos) (m : ℕ × ℕ) (t : Nat), cert.nNodes[j]? = some (q, m, t) →
          MatchesQ a d (r ++ [v]) q → MisereWin a d (r ++ [v])) := by
      intro v hv hnt'
      have hnodup' : (r ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnodup, List.nodup_singleton v, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
      have hlen' : (r ++ [v]).length ≤ (a - 1) * (d - 1) := by
        by_contra hgt
        exact hnt' (erdos_szekeres_run ha hd hnodup' (by omega))
      have hfuel : (a - 1) * (d - 1) + 1 - (r ++ [v]).length ≤ n := by
        simp only [List.length_append, List.length_singleton] at hlen' ⊢; omega
      exact ih (r ++ [v]) hnodup' hnt' hfuel
    constructor
    · intro i p e hget hm
      have hmem_p : (p, e) ∈ cert.pNodes.toList := by
        have hlt : i < cert.pNodes.size := by
          by_contra hge
          simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
        rw [Array.getElem?_eq_getElem hlt] at hget
        injection hget with heq
        rw [← heq]
        exact Array.getElem_mem_toList hlt
      have hp_ok := hp_all (p, e) hmem_p
      refine MisereLoss.mk (fun v hv hnt' => ?_)
      have hlive : incEnd r v + 1 < a ∧ decEnd r v + 1 < d := by
        rw [isTerminal_append_singleton_iff hnt v] at hnt'
        omega
      have hv_fib : v ∈ Fiber r (incEnd r v) (decEnd r v) := ⟨hv, rfl, rfl⟩
      have hfg_mem : (incEnd r v, decEnd r v) ∈ p :=
        (hm.2 (incEnd r v) (decEnd r v) hlive.1 hlive.2).mp ⟨v, hv_fib⟩
      obtain ⟨j, ⟨m, t⟩, hj⟩ := checkDensePEdges_spec hp_ok hfg_mem
      have hm' := matchesQ_append hm hv_fib hlive.1 hlive.2
      exact (hstep_ih v hv hnt').2 j (stepQ a d p (incEnd r v, decEnd r v)) m t hj hm'
    · intro j q m t hget hm
      have hmem_n : (q, m, t) ∈ cert.nNodes.toList := by
        have hlt : j < cert.nNodes.size := by
          by_contra hge
          simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
        rw [Array.getElem?_eq_getElem hlt] at hget
        injection hget with heq
        rw [← heq]
        exact Array.getElem_mem_toList hlt
      have hn_ok := hn_all (q, m, t) hmem_n
      simp only [List.contains_eq_mem, decide_eq_true_eq] at hn_ok
      rcases hn_ok with ⟨hm_mem, ht_match⟩
      cases hgetp : cert.pNodes[t]? with
      | none => simp [hgetp] at ht_match
      | some pentry =>
        rcases pentry with ⟨ppos, pe⟩
        simp only [hgetp, beq_iff_eq] at ht_match
        have hlive := hm.1 m hm_mem
        obtain ⟨v, hv_fib⟩ := (hm.2 m.1 m.2 hlive.1 hlive.2).mpr hm_mem
        have hnt' : ¬ IsTerminal a d (r ++ [v]) := by
          rw [isTerminal_append_singleton_iff hnt v, hv_fib.2.1, hv_fib.2.2]
          omega
        have hm' := matchesQ_append hm hv_fib hlive.1 hlive.2
        rw [ht_match] at hm'
        exact MisereWin.mk v hv_fib.1 hnt' ((hstep_ih v hv_fib.1 hnt').1 t ppos pe hgetp hm')

end DenseOrder

/-! ### Concrete 20-Node Winning Certificate for Misère `(5, 4)` on `ℚ` -/

/-- Exact 20-node winning-strategy DAG (6 P-nodes, 14 N-nodes) proving First Player wins
misère `(5, 4)` on `ℚ`. -/
def certQ_5_4 : DenseCert where
  pNodes := #[
    ([(0, 1), (1, 0)], [1, 13]),
    ([(0, 2), (1, 2), (2, 1), (2, 0)], [2, 9, 11, 12]),
    ([(1, 2), (2, 2), (3, 1), (3, 0)], [3, 6, 7, 8]),
    ([(2, 2), (3, 1)], [4, 5]),
    ([], []),
    ([(2, 2), (2, 1), (3, 0)], [6, 3, 10])
  ]
  nNodes := #[
    ([(0, 0)], (0, 0), 0),
    ([(0, 2), (1, 1), (1, 0)], (1, 1), 1),
    ([(1, 2), (2, 1), (2, 0)], (2, 1), 2),
    ([(2, 2), (3, 1), (3, 0)], (3, 0), 3),
    ([(3, 2), (3, 1)], (3, 2), 4),
    ([(2, 2), (3, 2)], (3, 2), 4),
    ([(3, 2), (3, 1), (3, 0)], (3, 2), 4),
    ([(1, 2), (2, 2), (3, 2)], (3, 2), 4),
    ([(1, 2), (2, 2), (3, 1)], (1, 2), 3),
    ([(2, 2), (2, 1), (2, 0)], (2, 0), 5),
    ([(2, 2), (2, 1), (3, 1)], (2, 1), 3),
    ([(0, 2), (1, 2), (2, 2), (3, 1), (3, 0)], (0, 2), 2),
    ([(0, 2), (1, 2), (2, 1), (3, 0)], (1, 2), 5),
    ([(0, 1), (1, 1), (2, 0)], (1, 1), 1)
  ]

theorem certQ_5_4_valid : checkDenseCert 5 4 certQ_5_4 = true := by decide

/-- First Player wins misère `(5, 4)` on `ℚ` (Albert et al. 2009, Theorem 9 + Prop. 7). -/
theorem misere_5_4_Q_first_wins : MisereWin 5 4 ([] : List ℚ) :=
  (denseCert_sound (α := ℚ) (by omega) (by omega) certQ_5_4_valid
    13 [] List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (by decide)).2
    0 [(0, 0)] (0, 0) 0 rfl (matchesQ_nil (by omega) (by omega))

/-- First Player wins normal `(6, 5)` on `ℚ` (by Lemma S applied to `misere_5_4_Q_first_wins`). -/
theorem normal_6_5_Q_first_wins : NormalWin 6 5 ([] : List ℚ) :=
  (normal_iff_misere_nil (α := ℚ) (a := 6) (d := 5) (by omega) (by omega)).1.mpr
    misere_5_4_Q_first_wins

end RunGameZ
