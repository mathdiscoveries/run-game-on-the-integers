/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.NormalBase1
public import RunGameZ.MaxLeanKernel

import Mathlib.Tactic

/-!
# Two-Sided Sharp Finite-Deck Reduction (`SharpFin`) for Normal Play on `Fin n`

Formalizes the exact two-sided boundary-forced reduction for normal play `(a, d)`
with `3 ≤ a` and `3 ≤ d` on arbitrary finite linear orders `α` satisfying
`(a - 1) * (d - 1) + 1 ≤ Fintype.card α` (in particular `Fin n` with
`n ≥ (a - 1) * (d - 1) + 1`). The forward and backward bisimulation theorems
(`matchesSharpFin_forward`, `matchesSharpFin_backward`), the empty-row realization
(`matchesSharpFin_nil_fin`), and certificate soundness (`pOnlySF_sound`) are all
proved under `3 ≤ a` and `3 ≤ d` (together with the deck-size bound).

Under the safe invariant `MatchesSharpFin` (no immediate winning move exists for the
player to move, so every unused card satisfies `f + 1 < a ∧ g + 1 < d`), Erdős–Szekeres
forces `r.length + 2 ≤ Fintype.card α`, so at least two unused cards always remain:
- Any move in `(a - 2, d - 2)` immediately hands the opponent a winning move (`NormalWin.term`)
  on any other unused card, so `(a - 2, d - 2)` is never played safely and has cap `0`.
- Any move in `(f, d - 2)` (`f + 2 < a`) avoids an immediate opponent win below it iff it is
  the least unused card (`bl = 0` at the head block).
- Any move in `(a - 2, g)` (`g + 2 < d`) avoids an immediate opponent win above it iff it is
  the greatest unused card (`ab = 0` at the last block).
- Interior moves (`f + 2 < a ∧ g + 2 < d`) always preserve the safe invariant.

This reduces the root cap for normal `(6, 5)` on `Fin n` from the base-1 cap `251` to
`capSF 6 5 0 0 = C(9, 5) - C(7, 4) - 1 = 90`, enabling a compact pure-kernel sharded
`P`-only certificate (`1,106` P-nodes) proving `∀ n ≥ 90, NormalWin 6 5 ([] : List (Fin n))`
(and hence `∀ n ≥ 251, NormalWin 6 5 ([] : List (Fin n))`) with zero external trust boundary.
-/

@[expose] public section

namespace RunGameZ

/-! ### 1. Sharp Finite-Deck Cap Function `capSF` -/

/-- Two-sided sharp finite-deck normal-play cap:
`Nat.choose (x + y) x - Nat.choose (x + y - 2) (x - 1) - 1` on live labels
`f + 1 < a ∧ g + 1 < d` (where `x = a - 1 - f`, `y = d - 1 - g`), and `0` on dead labels.
Equals `0` at the suicidal corner `(a - 2, d - 2)`, `d - 2 - g` on `f = a - 2`,
and `a - 2 - f` on `g = d - 2`. -/
def capSF (a d f g : ℕ) : ℕ :=
  if f + 1 < a ∧ g + 1 < d then
    Nat.choose ((a - 1 - f) + (d - 1 - g)) (a - 1 - f) -
    Nat.choose ((a - 1 - f) + (d - 1 - g) - 2) (a - 1 - f - 1) - 1
  else 0

theorem capSF_dead {a d f g : ℕ} (h : ¬ (f + 1 < a ∧ g + 1 < d)) : capSF a d f g = 0 := by
  simp [capSF, h]

theorem capSF_corner {a d f g : ℕ} (hf : f + 2 = a) (hg : g + 2 = d) : capSF a d f g = 0 := by
  have hlive : f + 1 < a ∧ g + 1 < d := by omega
  have hx : a - 1 - f = 1 := by omega
  have hy : d - 1 - g = 1 := by omega
  simp [capSF, hlive, hx, hy]

theorem capSF_edge_left {a d f g : ℕ} (hf : f + 2 = a) (hg : g + 1 < d) :
    capSF a d f g = d - 2 - g := by
  have hlive : f + 1 < a ∧ g + 1 < d := by omega
  have hx : a - 1 - f = 1 := by omega
  simp only [capSF, hlive, and_self, ↓reduceIte, hx, Nat.sub_self, Nat.choose_zero_right]
  have h1 : 1 + (d - 1 - g) = d - g := by omega
  rw [h1, Nat.choose_one_right]
  omega

private theorem choose_add_one_self : ∀ n : ℕ, Nat.choose (n + 1) n = n + 1
  | 0 => by decide
  | n + 1 => by
    rw [Nat.choose_succ_succ, Nat.choose_self, choose_add_one_self n]

theorem capSF_edge_right {a d f g : ℕ} (hf : f + 1 < a) (hg : g + 2 = d) :
    capSF a d f g = a - 2 - f := by
  have hlive : f + 1 < a ∧ g + 1 < d := by omega
  have hy : d - 1 - g = 1 := by omega
  simp only [capSF, hlive, and_self, ↓reduceIte, hy]
  have h1 : (a - 1 - f) + 1 - 2 = a - 1 - f - 1 := by omega
  rw [h1, Nat.choose_self, choose_add_one_self]
  omega

private theorem choose_mono_top (n k : ℕ) : Nat.choose n k ≤ Nat.choose (n + 1) k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.choose_succ_succ]
    exact Nat.le_add_left _ _

private theorem choose_sub_bound {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Nat.choose (x + y - 2) (x - 1) + 1 ≤ Nat.choose (x + y) x := by
  obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have h1 : (x' + 1) + (y' + 1) = (x' + y' + 1) + 1 := by omega
  have h2 : (x' + 1) + (y' + 1) - 2 = x' + y' := by omega
  have h3 : (x' + 1) - 1 = x' := by omega
  rw [h2, h3, h1, Nat.choose_succ_succ]
  have hm := choose_mono_top (x' + y') x'
  have hp : 1 ≤ Nat.choose (x' + y' + 1) (x' + 1) := Nat.choose_pos (by omega)
  simp only [Nat.succ_eq_add_one]
  omega

theorem capSF_recurrence_interior {a d f g : ℕ} (hf : f + 2 < a) (hg : g + 2 < d) :
    capSF a d f g = capSF a d (f + 1) g + capSF a d f (g + 1) + 1 := by
  let x := a - 1 - f
  let y := d - 1 - g
  have hx : 2 ≤ x := by omega
  have hy : 2 ≤ y := by omega
  have hL : capSF a d f g = Nat.choose (x + y) x - Nat.choose (x + y - 2) (x - 1) - 1 := by
    have h1 : f + 1 < a ∧ g + 1 < d := by omega
    simp [capSF, h1, x, y]
  have hR1 : capSF a d (f + 1) g =
      Nat.choose ((x - 1) + y) (x - 1) - Nat.choose ((x - 1) + y - 2) (x - 2) - 1 := by
    have h1 : f + 1 + 1 < a ∧ g + 1 < d := by omega
    have hx1 : a - 1 - (f + 1) = x - 1 := by omega
    have hx2 : x - 1 - 1 = x - 2 := by omega
    simp only [capSF, h1, and_self, ↓reduceIte, hx1, hx2, y]
  have hR2 : capSF a d f (g + 1) =
      Nat.choose (x + (y - 1)) x - Nat.choose (x + (y - 1) - 2) (x - 1) - 1 := by
    have h1 : f + 1 < a ∧ g + 1 + 1 < d := by omega
    have hy1 : d - 1 - (g + 1) = y - 1 := by omega
    simp only [capSF, h1, and_self, ↓reduceIte, hy1, x]
  rw [hL, hR1, hR2]
  have hb1 := choose_sub_bound (x := x - 1) (y := y) (by omega) (by omega)
  have hx2_sub : x - 1 - 1 = x - 2 := by omega
  rw [hx2_sub] at hb1
  have hb2 := choose_sub_bound (x := x) (y := y - 1) (by omega) (by omega)
  have htop_eq : x + (y - 1) = (x - 1) + y := by omega
  have htop_succ : x + y = ((x - 1) + y) + 1 := by omega
  have htop_k : x = (x - 1) + 1 := by omega
  have htop_ch : Nat.choose (x + y) x =
      Nat.choose ((x - 1) + y) (x - 1) + Nat.choose ((x - 1) + y) x := by
    rw [htop_succ]
    conv_lhs => rw [htop_k]
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← htop_k]
  have hbot_succ : x + y - 2 = ((x - 1) + y - 2) + 1 := by omega
  have hbot_k : x - 1 = (x - 2) + 1 := by omega
  have hbot_ch : Nat.choose (x + y - 2) (x - 1) =
      Nat.choose ((x - 1) + y - 2) (x - 2) + Nat.choose ((x - 1) + y - 2) (x - 1) := by
    rw [hbot_succ]
    conv_lhs => rw [hbot_k]
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hbot_k]
  rw [htop_eq] at hb2 ⊢
  rw [htop_ch, hbot_ch]
  omega

theorem capSF_pos_iff {a d f g : ℕ} :
    1 ≤ capSF a d f g ↔ f + 1 < a ∧ g + 1 < d ∧ ¬ (f + 2 = a ∧ g + 2 = d) := by
  constructor
  · intro hpos
    by_cases hlive : f + 1 < a ∧ g + 1 < d
    · refine ⟨hlive.1, hlive.2, ?_⟩
      rintro ⟨hf, hg⟩
      rw [capSF_corner hf hg] at hpos
      omega
    · rw [capSF_dead hlive] at hpos
      omega
  · rintro ⟨hf, hg, hnc⟩
    by_cases hf2 : f + 2 = a
    · rw [capSF_edge_left hf2 hg]; omega
    · by_cases hg2 : g + 2 = d
      · rw [capSF_edge_right hf hg2]; omega
      · rw [capSF_recurrence_interior (by omega) (by omega)]; omega

theorem capSF_recurrence {a d f g : ℕ} (hpos : 1 ≤ capSF a d f g) :
    capSF a d f g = capSF a d (f + 1) g + capSF a d f (g + 1) + 1 := by
  rcases capSF_pos_iff.mp hpos with ⟨hf, hg, hnc⟩
  by_cases hf2 : f + 2 = a
  · rw [capSF_edge_left hf2 hg, capSF_dead (by omega), capSF_edge_left hf2 (by omega)]
    omega
  · by_cases hg2 : g + 2 = d
    · rw [capSF_edge_right hf hg2, capSF_edge_right (by omega) hg2, capSF_dead (by omega)]
      omega
    · exact capSF_recurrence_interior (by omega) (by omega)

theorem capSF_anti_left {a d f g : ℕ} : capSF a d (f + 1) g ≤ capSF a d f g := by
  by_cases hpos : 1 ≤ capSF a d f g
  · rw [capSF_recurrence hpos]; omega
  · have h0 : capSF a d (f + 1) g = 0 := by
      by_contra hne
      have hpos' : 1 ≤ capSF a d (f + 1) g := by omega
      rcases capSF_pos_iff.mp hpos' with ⟨hf, hg, _⟩
      have : 1 ≤ capSF a d f g := capSF_pos_iff.mpr ⟨by omega, hg, by omega⟩
      omega
    omega

theorem capSF_anti_right {a d f g : ℕ} : capSF a d f (g + 1) ≤ capSF a d f g := by
  by_cases hpos : 1 ≤ capSF a d f g
  · rw [capSF_recurrence hpos]; omega
  · have h0 : capSF a d f (g + 1) = 0 := by
      by_contra hne
      have hpos' : 1 ≤ capSF a d f (g + 1) := by omega
      rcases capSF_pos_iff.mp hpos' with ⟨hf, hg, _⟩
      have : 1 ≤ capSF a d f g := capSF_pos_iff.mpr ⟨hf, by omega, by omega⟩
      omega
    omega

theorem capSF_anti {a d f₁ g₁ f₂ g₂ : ℕ} (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    capSF a d f₂ g₂ ≤ capSF a d f₁ g₁ := by
  have h1 : ∀ k, capSF a d (f₁ + k) g₁ ≤ capSF a d f₁ g₁ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans capSF_anti_left ih
  have h2 : ∀ k, capSF a d f₂ (g₁ + k) ≤ capSF a d f₂ g₁ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans capSF_anti_right ih
  have hf_eq : f₁ + (f₂ - f₁) = f₂ := by omega
  have hg_eq : g₁ + (g₂ - g₁) = g₂ := by omega
  calc capSF a d f₂ g₂ = capSF a d f₂ (g₁ + (g₂ - g₁)) := by rw [hg_eq]
    _ ≤ capSF a d f₂ g₁ := h2 (g₂ - g₁)
    _ = capSF a d (f₁ + (f₂ - f₁)) g₁ := by rw [hf_eq]
    _ ≤ capSF a d f₁ g₁ := h1 (f₂ - f₁)

/-- Exact root sharp finite-deck cap for normal `(6, 5)`: `C(9, 5) - C(7, 4) - 1 = 90`. -/
theorem capSF_6_5_zero_zero : capSF 6 5 0 0 = 90 := by decide

/-! ### 2. Executable Finite-Block State & Transition Engine -/

/-- Canonical sorted list of nonempty `capSF`-positive blocks `((f, g), s)` (`1 ≤ s ≤ capSF`). -/
abbrev SFPos := List ((ℕ × ℕ) × ℕ)

/-- Strict canonical sorting invariant on keys of an `SFPos`. -/
def SortedSF (pos : SFPos) : Prop :=
  (pos.map Prod.fst).Pairwise (fun p q => labelLt p q = true)

theorem SortedSF.nodup {pos : SFPos} (hs : SortedSF pos) : (pos.map Prod.fst).Nodup :=
  hs.imp (fun h => labelLt_ne h)

/-- Look up the capped finite size for label `fg` in `pos` (`0` if absent). -/
def lookupSF : SFPos → ℕ × ℕ → ℕ
  | [], _ => 0
  | (p, s) :: rest, fg => if p == fg then s else lookupSF rest fg

theorem lookupSF_eq_of_mem {pos : SFPos} (hnd : (pos.map Prod.fst).Nodup)
    {fg : ℕ × ℕ} {s : ℕ} (hmem : (fg, s) ∈ pos) : lookupSF pos fg = s := by
  induction pos with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨p, s₀⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    simp only [lookupSF]
    rcases hmem with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp
    · have hne : p ≠ fg := fun h => hnd.1 (h ▸ List.mem_map_of_mem htl)
      simp [beq_false_of_ne hne, ih hnd.2 htl]

theorem lookupSF_eq_zero_of_notMem {pos : SFPos} {fg : ℕ × ℕ}
    (hnot : fg ∉ pos.map Prod.fst) : lookupSF pos fg = 0 := by
  induction pos with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, s₀⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [lookupSF, beq_false_of_ne (Ne.symm hnot.1), Bool.false_eq_true, ↓reduceIte]
    exact ih hnot.2

theorem mem_of_lookupSF_pos {pos : SFPos} {fg : ℕ × ℕ} (hpos : 1 ≤ lookupSF pos fg) :
    (fg, lookupSF pos fg) ∈ pos := by
  induction pos with
  | nil => simp [lookupSF] at hpos
  | cons hd tl ih =>
    rcases hd with ⟨p, s₀⟩
    simp only [lookupSF] at hpos ⊢
    split_ifs at hpos ⊢ with h
    · have hp : p = fg := eq_of_beq h
      subst hp
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hpos)

/-- Insert a positive, already-capped count `s'` into sorted `pos`, merging equal keys at cap `c`. -/
def insertSFGo (c : ℕ) (fg : ℕ × ℕ) (s' : ℕ) : SFPos → SFPos
  | [] => [(fg, s')]
  | (p, s) :: rest =>
    if p == fg then (p, min (s + s') c) :: rest
    else if labelLt fg p then (fg, s') :: (p, s) :: rest
    else (p, s) :: insertSFGo c fg s' rest

/-- Insert `(fg, s)` into `pos`, dropping empty (`s = 0`) or dead (`capSF = 0`) entries. -/
def insertSF (a d : ℕ) (fg : ℕ × ℕ) (s : ℕ) (pos : SFPos) : SFPos :=
  let c := capSF a d fg.1 fg.2
  if s == 0 || c == 0 then pos
  else insertSFGo c fg (min s c) pos

private theorem insertSF_def (a d : ℕ) (fg : ℕ × ℕ) (s : ℕ) (pos : SFPos) :
    insertSF a d fg s pos =
      if (s == 0 || capSF a d fg.1 fg.2 == 0) = true then pos
      else insertSFGo (capSF a d fg.1 fg.2) fg (min s (capSF a d fg.1 fg.2)) pos := rfl

theorem insertSFGo_keys_mem (c : ℕ) (fg : ℕ × ℕ) (s' : ℕ) (pos : SFPos) (x : ℕ × ℕ) :
    x ∈ (insertSFGo c fg s' pos).map Prod.fst ↔ x = fg ∨ x ∈ pos.map Prod.fst := by
  induction pos with
  | nil => simp [insertSFGo]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [insertSFGo]
    split_ifs with h1 h2
    · have hp : p = fg := eq_of_beq h1
      subst hp
      simp only [List.map_cons, List.mem_cons]; tauto
    · simp only [List.map_cons, List.mem_cons]
    · simp only [List.map_cons, List.mem_cons, ih]; tauto

theorem insertSFGo_sorted (c : ℕ) (fg : ℕ × ℕ) (s' : ℕ) {pos : SFPos}
    (hs : SortedSF pos) : SortedSF (insertSFGo c fg s' pos) := by
  induction pos with
  | nil => simp [SortedSF, insertSFGo]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [SortedSF, List.map_cons, List.pairwise_cons] at hs
    simp only [insertSFGo]
    split_ifs with h1 h2
    · simpa [SortedSF, List.map_cons, List.pairwise_cons] using hs
    · simp only [SortedSF, List.map_cons, List.pairwise_cons, List.mem_cons]
      refine ⟨fun q hq => ?_, hs.1, hs.2⟩
      rcases hq with rfl | hq
      · exact h2
      · exact labelLt_trans h2 (hs.1 q hq)
    · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
      have hlt : labelLt p fg = true := (labelLt_total hne).resolve_right (by simpa using h2)
      simp only [SortedSF, List.map_cons, List.pairwise_cons, insertSFGo_keys_mem]
      refine ⟨fun q hq => ?_, ih hs.2⟩
      rcases hq with rfl | hq
      · exact hlt
      · exact hs.1 q hq

theorem insertSF_sorted (a d : ℕ) (fg : ℕ × ℕ) (s : ℕ) {pos : SFPos}
    (hs : SortedSF pos) : SortedSF (insertSF a d fg s pos) := by
  rw [insertSF_def]
  split_ifs
  · exact hs
  · exact insertSFGo_sorted _ _ _ hs

theorem insertSF_bounds (a d : ℕ) (fg : ℕ × ℕ) (s : ℕ) {pos : SFPos}
    (hb : ∀ b ∈ pos, 1 ≤ b.2 ∧ b.2 ≤ capSF a d b.1.1 b.1.2) :
    ∀ b ∈ insertSF a d fg s pos, 1 ≤ b.2 ∧ b.2 ≤ capSF a d b.1.1 b.1.2 := by
  rw [insertSF_def]
  split_ifs with h0
  · exact hb
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0
    set c := capSF a d fg.1 fg.2
    have hpos_s : 1 ≤ min s c := by omega
    have hle_s : min s c ≤ c := Nat.min_le_right _ _
    suffices ∀ (L : SFPos), (∀ b ∈ L, 1 ≤ b.2 ∧ b.2 ≤ capSF a d b.1.1 b.1.2) →
        ∀ b ∈ insertSFGo c fg (min s c) L, 1 ≤ b.2 ∧ b.2 ≤ capSF a d b.1.1 b.1.2 by
      exact this pos hb
    intro L
    induction L with
    | nil =>
      intro _ b hmem
      simp only [insertSFGo, List.mem_singleton] at hmem
      subst hmem
      exact ⟨hpos_s, hle_s⟩
    | cons hd tl ih =>
      intro hL b hmem
      rcases hd with ⟨p, s₀⟩
      simp only [insertSFGo] at hmem
      split_ifs at hmem with h1 h2
      · have hp : p = fg := eq_of_beq h1
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htl
        · have hs₀ := hL (p, s₀) List.mem_cons_self
          dsimp only at hs₀ ⊢
          rw [hp]
          exact ⟨by omega, Nat.min_le_right _ _⟩
        · exact hL b (List.mem_cons_of_mem _ htl)
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | rfl | htl
        · exact ⟨hpos_s, hle_s⟩
        · exact hL _ List.mem_cons_self
        · exact hL b (List.mem_cons_of_mem _ htl)
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htl
        · exact hL _ List.mem_cons_self
        · exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) b htl

theorem lookupSF_insertSFGo_ne (c : ℕ) (fg fg' : ℕ × ℕ) (s' : ℕ) (pos : SFPos) (hne : fg' ≠ fg) :
    lookupSF (insertSFGo c fg s' pos) fg' = lookupSF pos fg' := by
  induction pos with
  | nil => simp [insertSFGo, lookupSF, beq_false_of_ne (Ne.symm hne)]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [insertSFGo]
    split_ifs with h1 h2
    · have hp : p = fg := eq_of_beq h1
      subst hp
      simp [lookupSF, beq_false_of_ne (Ne.symm hne)]
    · simp [lookupSF, beq_false_of_ne (Ne.symm hne)]
    · simp only [lookupSF]
      split_ifs
      · rfl
      · exact ih

theorem lookupSF_insertSFGo_self (c : ℕ) (fg : ℕ × ℕ) (s' : ℕ) {pos : SFPos}
    (hs : SortedSF pos) (hs'_le : s' ≤ c) :
    lookupSF (insertSFGo c fg s' pos) fg = min (lookupSF pos fg + s') c := by
  induction pos with
  | nil => simp [insertSFGo, lookupSF, Nat.min_eq_left hs'_le]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [SortedSF, List.map_cons, List.pairwise_cons] at hs
    simp only [insertSFGo, lookupSF]
    split_ifs with h1 h2
    · simp [lookupSF, h1]
    · have hnotmem : fg ∉ tl.map Prod.fst := by
        intro hmem
        have hlt := labelLt_trans h2 (hs.1 fg hmem)
        rw [labelLt_irrefl] at hlt
        simp at hlt
      have hzero : lookupSF tl fg = 0 := lookupSF_eq_zero_of_notMem hnotmem
      simp [lookupSF, hzero, Nat.min_eq_left hs'_le]
    · simp only [lookupSF, h1, Bool.false_eq_true, ↓reduceIte]
      exact ih hs.2

theorem lookupSF_insertSF (a d : ℕ) (fg fg' : ℕ × ℕ) (s : ℕ) {pos : SFPos}
    (hs : SortedSF pos) (hb : ∀ b ∈ pos, 1 ≤ b.2 ∧ b.2 ≤ capSF a d b.1.1 b.1.2)
    (hpos' : 1 ≤ capSF a d fg'.1 fg'.2) :
    lookupSF (insertSF a d fg s pos) fg' =
      if fg = fg' then min (lookupSF pos fg' + s) (capSF a d fg'.1 fg'.2)
      else lookupSF pos fg' := by
  have hle_pos : lookupSF pos fg' ≤ capSF a d fg'.1 fg'.2 := by
    by_cases hz : lookupSF pos fg' = 0
    · omega
    · exact (hb _ (mem_of_lookupSF_pos (by omega))).2
  by_cases heq : fg = fg'
  · subst heq
    simp only [↓reduceIte]
    rw [insertSF_def]
    split_ifs with h0
    · simp only [Bool.or_eq_true, beq_iff_eq] at h0
      rcases h0 with rfl | hc0
      · simp [Nat.min_eq_left hle_pos]
      · omega
    · rw [lookupSF_insertSFGo_self _ _ _ hs (Nat.min_le_right _ _)]
      omega
  · simp only [heq, ↓reduceIte]
    rw [insertSF_def]
    split_ifs with h0
    · rfl
    · exact lookupSF_insertSFGo_ne _ _ _ _ _ (Ne.symm heq)

/-- One-step transition on `SFPos` when playing a card in fiber `fg` with split `(bl, ab)`. -/
def stepSF (a d : ℕ) (pos : SFPos) (fg : ℕ × ℕ) (bl ab : ℕ) : SFPos :=
  pos.foldl (fun acc entry =>
    let p := entry.1
    let s := entry.2
    if p == fg then
      insertSF a d (fg.1 + 1, fg.2) ab (insertSF a d (fg.1, fg.2 + 1) bl acc)
    else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
      insertSF a d (p.1, max p.2 (fg.2 + 1)) s acc
    else
      insertSF a d (max p.1 (fg.1 + 1), p.2) s acc) []

theorem stepSF_sorted (a d : ℕ) (pos : SFPos) (fg : ℕ × ℕ) (bl ab : ℕ) :
    SortedSF (stepSF a d pos fg bl ab) := by
  suffices ∀ (L acc : SFPos), SortedSF acc →
      SortedSF (L.foldl (fun acc entry =>
        let p := entry.1; let s := entry.2
        if p == fg then
          insertSF a d (fg.1 + 1, fg.2) ab (insertSF a d (fg.1, fg.2 + 1) bl acc)
        else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
          insertSF a d (p.1, max p.2 (fg.2 + 1)) s acc
        else
          insertSF a d (max p.1 (fg.1 + 1), p.2) s acc) acc) by
    exact this pos [] (by simp [SortedSF])
  intro L
  induction L with
  | nil => intro acc hacc; exact hacc
  | cons hd tl ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · exact insertSF_sorted _ _ _ _ (insertSF_sorted _ _ _ _ hacc)
    · exact insertSF_sorted _ _ _ _ hacc
    · exact insertSF_sorted _ _ _ _ hacc

theorem stepSF_bounds (a d : ℕ) (pos : SFPos) (fg : ℕ × ℕ) (bl ab : ℕ) :
    ∀ b ∈ stepSF a d pos fg bl ab, 1 ≤ b.2 ∧ b.2 ≤ capSF a d b.1.1 b.1.2 := by
  suffices ∀ (L acc : SFPos),
      (∀ b ∈ acc, 1 ≤ b.2 ∧ b.2 ≤ capSF a d b.1.1 b.1.2) →
      ∀ b ∈ L.foldl (fun acc entry =>
        let p := entry.1; let s := entry.2
        if p == fg then
          insertSF a d (fg.1 + 1, fg.2) ab (insertSF a d (fg.1, fg.2 + 1) bl acc)
        else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
          insertSF a d (p.1, max p.2 (fg.2 + 1)) s acc
        else
          insertSF a d (max p.1 (fg.1 + 1), p.2) s acc) acc,
      1 ≤ b.2 ∧ b.2 ≤ capSF a d b.1.1 b.1.2 by
    exact this pos [] (by simp)
  intro L
  induction L with
  | nil => intro acc hacc; exact hacc
  | cons hd tl ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · exact insertSF_bounds _ _ _ _ (insertSF_bounds _ _ _ _ hacc)
    · exact insertSF_bounds _ _ _ _ hacc
    · exact insertSF_bounds _ _ _ _ hacc

/-- Check whether `fg` is the head block of `pos`. -/
def isHeadSF (pos : SFPos) (fg : ℕ × ℕ) : Bool :=
  match pos with
  | (p, _) :: _ => p == fg
  | [] => false

/-- Check whether `fg` is the last block of `pos`. -/
def isLastSF : SFPos → ℕ × ℕ → Bool
  | [], _ => false
  | [(p, _)], fg => p == fg
  | _ :: rest, fg => isLastSF rest fg

/-- Safe finite-deck normal-play splits `(bl, ab)` for a block `(fg, s)`:
- at `g + 2 = d`: only the head block may be played, taking the least card (`bl = 0`);
- at `f + 2 = a`: only the last block may be played, taking the greatest card (`ab = 0`);
- in the interior: all `s` splits capped at `(capSF(f, g+1), capSF(f+1, g))`. -/
def sfSplits (a d : ℕ) (isHead isLast : Bool) (fg : ℕ × ℕ) (s : ℕ) : List (ℕ × ℕ) :=
  let cL := capSF a d fg.1 (fg.2 + 1)
  let cR := capSF a d (fg.1 + 1) fg.2
  if fg.2 + 2 == d then
    if isHead then [(0, min (s - 1) cR)] else []
  else if fg.1 + 2 == a then
    if isLast then [(min (s - 1) cL, 0)] else []
  else
    (List.range s).map (fun i => (min i cL, min (s - 1 - i) cR))

/-- Helper enumerating all safe `SharpFin` next positions with exact head/last flags. -/
def allSFMovesGo (a d : ℕ) (full : SFPos) (isFirst : Bool) : SFPos → List SFPos
  | [] => []
  | [(fg, s)] =>
    (sfSplits a d isFirst true fg s).map (fun (bl, ab) => stepSF a d full fg bl ab)
  | (fg, s) :: rest =>
    (sfSplits a d isFirst false fg s).map (fun (bl, ab) => stepSF a d full fg bl ab) ++
    allSFMovesGo a d full false rest

/-- All safe `SharpFin` successor positions from `pos`. -/
def allSFMoves (a d : ℕ) (pos : SFPos) : List SFPos :=
  allSFMovesGo a d pos true pos

private theorem mem_allSFMovesGo {a d : ℕ} {full L : SFPos} {isFirst : Bool}
    {fg : ℕ × ℕ} {s bl ab : ℕ}
    (hmem : (fg, s) ∈ L)
    (hsp : (bl, ab) ∈ sfSplits a d (isFirst && isHeadSF L fg) (isLastSF L fg) fg s)
    (hnd : (L.map Prod.fst).Nodup) :
    stepSF a d full fg bl ab ∈ allSFMovesGo a d full isFirst L := by
  induction L generalizing isFirst with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨p, s₀⟩
    cases tl with
    | nil =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      simp only [isHeadSF, isLastSF, beq_self_eq_true, Bool.and_true] at hsp
      simp only [allSFMovesGo, List.mem_map]
      exact ⟨(bl, ab), hsp, rfl⟩
    | cons hd2 tl2 =>
      have hnd_hd : p ∉ (hd2 :: tl2).map Prod.fst := (List.nodup_cons.mp hnd).1
      have hnd_tl : ((hd2 :: tl2).map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      simp only [allSFMovesGo, List.mem_append, List.mem_map]
      rcases List.mem_cons.mp hmem with heq | htl
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hnot_last : isLastSF (hd2 :: tl2) fg = false := by
          suffices ∀ (M : SFPos), fg ∉ M.map Prod.fst → isLastSF M fg = false from
            this (hd2 :: tl2) hnd_hd
          intro M
          induction M with
          | nil => intro _; rfl
          | cons m ms ihm =>
            cases ms with
            | nil =>
              intro hm
              simp only [List.map_cons, List.mem_cons, not_or] at hm
              simp [isLastSF, beq_false_of_ne (Ne.symm hm.1)]
            | cons m2 ms2 =>
              intro hm
              exact ihm (fun h => hm (List.mem_cons_of_mem _ h))
        simp only [isHeadSF, isLastSF, beq_self_eq_true, Bool.and_true, hnot_last] at hsp
        exact Or.inl ⟨(bl, ab), hsp, rfl⟩
      · right
        have hne : p ≠ fg := fun h => hnd_hd (h ▸ List.mem_map_of_mem (f := Prod.fst) htl)
        simp only [isHeadSF, isLastSF, beq_false_of_ne hne, Bool.and_false] at hsp
        have hsp' : (bl, ab) ∈ sfSplits a d (false && isHeadSF (hd2 :: tl2) fg)
            (isLastSF (hd2 :: tl2) fg) fg s := by
          simpa using hsp
        exact ih htl hsp' hnd_tl

theorem mem_allSFMoves {a d : ℕ} {pos : SFPos} {fg : ℕ × ℕ} {s bl ab : ℕ}
    (hnd : (pos.map Prod.fst).Nodup) (hmem : (fg, s) ∈ pos)
    (hsp : (bl, ab) ∈ sfSplits a d (isHeadSF pos fg) (isLastSF pos fg) fg s) :
    stepSF a d pos fg bl ab ∈ allSFMoves a d pos := by
  have hsp' : (bl, ab) ∈ sfSplits a d (true && isHeadSF pos fg) (isLastSF pos fg) fg s := by
    simpa using hsp
  exact mem_allSFMovesGo hmem hsp' hnd

/-- Decode a bit-packed `Nat` `SharpFin` move witness
`w = (((targetP * 16 + f) * 16 + g) * 512 + bl) * 512 + ab`. -/
def decodeMoveSF (w : ℕ) : (ℕ × ℕ) × ℕ × ℕ × ℕ :=
  let ab := w % 512
  let w1 := w / 512
  let bl := w1 % 512
  let w2 := w1 / 512
  let g := w2 % 16
  let w3 := w2 / 16
  let f := w3 % 16
  let targetP := w3 / 16
  ((f, g), bl, ab, targetP)

/-- Verify a single packed winning-reply witness `w` for an N-position `q` in `SharpFin`. -/
def checkSFReply (a d : ℕ) (pTable : BinTree SFPos) (q : SFPos) (w : ℕ) : Bool :=
  let (fg, bl, ab, targetP) := decodeMoveSF w
  let s := lookupSF q fg
  if s == 0 then false
  else
    (sfSplits a d (isHeadSF q fg) (isLastSF q fg) fg s).contains (bl, ab) &&
    match pTable.get? targetP with
    | some ppos => stepSF a d q fg bl ab == ppos
    | none => false

def checkSFReplies (a d : ℕ) (pTable : BinTree SFPos) :
    List SFPos → List ℕ → Bool
  | [], [] => true
  | q :: qs, w :: ws =>
    checkSFReply a d pTable q w && checkSFReplies a d pTable qs ws
  | _, _ => false

def checkPNodeSF (a d : ℕ) (pTable : BinTree SFPos) (pos : SFPos) (ws : List ℕ) : Bool :=
  checkSFReplies a d pTable (dedupList (allSFMoves a d pos)) ws

def checkPTreeSF (a d : ℕ) (rootTable : BinTree SFPos) :
    BinTree SFPos → BinTree (List ℕ) → Bool
  | .empty, .empty => true
  | .node pos pl pr, .node ws wl wr =>
    checkPNodeSF a d rootTable pos ws &&
    checkPTreeSF a d rootTable pl wl &&
    checkPTreeSF a d rootTable pr wr
  | _, _ => false

theorem checkPTreeSF_node2 {a d : ℕ} {rt pL pR : BinTree SFPos}
    {wL wR : BinTree (List ℕ)} {p0 : SFPos} {w0 : List ℕ}
    (h0 : checkPNodeSF a d rt p0 w0 = true)
    (hL : checkPTreeSF a d rt pL wL = true)
    (hR : checkPTreeSF a d rt pR wR = true) :
    checkPTreeSF a d rt (.node p0 pL pR) (.node w0 wL wR) = true := by
  simp [checkPTreeSF, h0, hL, hR]

theorem checkPTreeSF_node4 {a d : ℕ} {rt pLL pLR pRL pRR : BinTree SFPos}
    {wLL wLR wRL wRR : BinTree (List ℕ)} {p0 p1 p2 : SFPos} {w0 w1 w2 : List ℕ}
    (h0 : checkPNodeSF a d rt p0 w0 = true)
    (h1 : checkPNodeSF a d rt p1 w1 = true)
    (h2 : checkPNodeSF a d rt p2 w2 = true)
    (hLL : checkPTreeSF a d rt pLL wLL = true)
    (hLR : checkPTreeSF a d rt pLR wLR = true)
    (hRL : checkPTreeSF a d rt pRL wRL = true)
    (hRR : checkPTreeSF a d rt pRR wRR = true) :
    checkPTreeSF a d rt
      (.node p0 (.node p1 pLL pLR) (.node p2 pRL pRR))
      (.node w0 (.node w1 wLL wLR) (.node w2 wRL wRR)) = true := by
  simp [checkPTreeSF, h0, h1, h2, hLL, hLR, hRL, hRR]

theorem checkPTreeSF_get? {a d : ℕ} {rootTable t : BinTree SFPos}
    {wt : BinTree (List ℕ)} (h : checkPTreeSF a d rootTable t wt = true) :
    ∀ {i : ℕ} {pos : SFPos}, t.get? i = some pos →
      ∃ ws : List ℕ, checkPNodeSF a d rootTable pos ws = true := by
  induction t generalizing wt with
  | empty => intro i pos hget; simp [BinTree.get?] at hget
  | node p pl pr ihl ihr =>
    cases wt with
    | empty => simp [checkPTreeSF] at h
    | node ws wl wr =>
      simp only [checkPTreeSF, Bool.and_eq_true] at h
      intro i pos hget
      cases i with
      | zero =>
        simp only [BinTree.get?, Option.some.injEq] at hget
        subst hget; exact ⟨ws, h.1.1⟩
      | succ n =>
        simp only [BinTree.get?] at hget
        split_ifs at hget
        · exact ihl h.1.2 hget
        · exact ihr h.2 hget

private theorem checkSFReplies_spec {a d : ℕ} {pTable : BinTree SFPos}
    {qs : List SFPos} {ws : List ℕ}
    (h : checkSFReplies a d pTable qs ws = true) {q : SFPos} (hq : q ∈ qs) :
    ∃ w : ℕ, checkSFReply a d pTable q w = true := by
  induction qs generalizing ws with
  | nil => simp at hq
  | cons q₀ qs' ih =>
    cases ws with
    | nil => simp [checkSFReplies] at h
    | cons w₀ ws' =>
      simp only [checkSFReplies, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨w₀, h.1⟩
      · exact ih h.2 hq

/-! ### 3. Exact `SharpFin` Relational Invariant & Bisimulation -/

section SharpFinBisim

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- Exact safe relational invariant for `SharpFin` on a finite deck `α`:
- `r` is non-terminal for `(a, d)`,
- every unused card is live (`incEnd r u + 1 < a ∧ decEnd r u + 1 < d`),
- `pos` is strictly sorted with all entries in `1 ≤ s ≤ capSF a d f g`,
- for every `capSF`-positive label `(f, g)`, `min (Fiber r f g).ncard (capSF a d f g) = lookupSF pos (f, g)`. -/
def MatchesSharpFin (a d : ℕ) (r : List α) (pos : SFPos) : Prop :=
  ¬ IsTerminal a d r ∧
  (∀ u : α, u ∉ r → incEnd r u + 1 < a ∧ decEnd r u + 1 < d) ∧
  SortedSF pos ∧
  (∀ b ∈ pos, 1 ≤ b.2 ∧ b.2 ≤ capSF a d b.1.1 b.1.2) ∧
  (∀ f g, 1 ≤ capSF a d f g →
    min (Fiber r f g).ncard (capSF a d f g) = lookupSF pos (f, g))

omit [Fintype α] in
theorem matchesSharpFin_not_terminal_step {a d : ℕ} {r : List α} {pos : SFPos}
    (hm : MatchesSharpFin a d r pos) {v : α} (hv : v ∉ r) :
    ¬ IsTerminal a d (r ++ [v]) := by
  rw [isTerminal_append_singleton_iff hm.1]
  have hlive := hm.2.1 v hv
  omega

/-- Under `MatchesSharpFin` with `1 ≤ a`, `1 ≤ d`, `r.Nodup`, and
`Fintype.card α ≥ (a - 1) * (d - 1) + 1`, no single move can complete a terminal run, so
`r.length + 1 < Fintype.card α`: after any single move `v ∉ r`, at least one further unused
card `u ∉ r ++ [v]` always exists. -/
theorem matchesSharpFin_exists_second_unused {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hcard : (a - 1) * (d - 1) + 1 ≤ Fintype.card α)
    {r : List α} {pos : SFPos} (hnd : r.Nodup) (hm : MatchesSharpFin a d r pos)
    {v : α} (hv : v ∉ r) :
    ∃ u : α, u ∉ r ++ [v] := by
  have hnd' : (r ++ [v]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton v, fun y hy z hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
  have hnt' := matchesSharpFin_not_terminal_step hm hv
  have hlen' : (r ++ [v]).length ≤ (a - 1) * (d - 1) := by
    by_contra hgt
    exact hnt' (erdos_szekeres_run ha hd hnd' (by omega))
  exact exists_notMem_of_length_lt_card (by omega : (r ++ [v]).length < Fintype.card α)

/-- Core transition lemma for `stepSF`: if playing `v ∈ Fiber r fg.1 fg.2` preserves the safe
invariant and matches the capped split sizes `(bl, ab)`, then `stepSF a d pos fg bl ab` matches
`r ++ [v]`. -/
theorem matchesSharpFin_stepSF {a d : ℕ} {r : List α} {pos : SFPos} {fg : ℕ × ℕ} {v : α}
    {bl ab : ℕ}
    (hm : MatchesSharpFin a d r pos) (hv : v ∈ Fiber r fg.1 fg.2)
    (hnt' : ¬ IsTerminal a d (r ++ [v]))
    (hsafe' : ∀ u : α, u ∉ r ++ [v] → incEnd (r ++ [v]) u + 1 < a ∧ decEnd (r ++ [v]) u + 1 < d)
    (hbl : 1 ≤ capSF a d fg.1 (fg.2 + 1) →
      min {u ∈ Fiber r fg.1 fg.2 | u < v}.ncard (capSF a d fg.1 (fg.2 + 1)) =
      min bl (capSF a d fg.1 (fg.2 + 1)))
    (hab : 1 ≤ capSF a d (fg.1 + 1) fg.2 →
      min {u ∈ Fiber r fg.1 fg.2 | v < u}.ncard (capSF a d (fg.1 + 1) fg.2) =
      min ab (capSF a d (fg.1 + 1) fg.2)) :
    MatchesSharpFin a d (r ++ [v]) (stepSF a d pos fg bl ab) := by
  refine ⟨hnt', hsafe', stepSF_sorted a d pos fg bl ab, stepSF_bounds a d pos fg bl ab, ?_⟩
  intro f' g' hpos'
  let fg' : ℕ × ℕ := (f', g')
  let c' := capSF a d f' g'
  have hins_step : ∀ (acc : SFPos) (S_acc S_new : Set α) (q : ℕ × ℕ) (s c_new : ℕ),
      SortedSF acc →
      (∀ b ∈ acc, 1 ≤ b.2 ∧ b.2 ≤ capSF a d b.1.1 b.1.2) →
      min S_acc.ncard c' = lookupSF acc fg' →
      (q = fg' → c' ≤ c_new ∧ Disjoint S_acc S_new ∧ min S_new.ncard c_new = min s c_new) →
      min (S_acc ∪ if q = fg' then S_new else ∅).ncard c' =
        lookupSF (insertSF a d q s acc) fg' := by
    intro acc S_acc S_new q s c_new hs_acc hb_acc hacc hnew
    rw [lookupSF_insertSF a d q fg' s hs_acc hb_acc hpos']
    by_cases heq : q = fg'
    · simp only [heq, ↓reduceIte]
      rcases hnew heq with ⟨hle, hdisj, hSnew⟩
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      dsimp only [fg', c'] at hacc hle ⊢
      omega
    · simp only [heq, ↓reduceIte, Set.union_empty]
      exact hacc
  have hfold : ∀ (L acc : SFPos) (S_acc : Set α),
      SortedSF acc →
      (∀ b ∈ acc, 1 ≤ b.2 ∧ b.2 ≤ capSF a d b.1.1 b.1.2) →
      (L.map Prod.fst).Nodup →
      (∀ b ∈ L, b ∈ pos) →
      min S_acc.ncard c' = lookupSF acc fg' →
      (∀ b ∈ L, Disjoint S_acc (Fiber r b.1.1 b.1.2)) →
      min (S_acc ∪ ⋃ b ∈ L, base1Contrib r v fg fg' b.1).ncard c' =
        lookupSF (L.foldl (fun acc entry =>
          let p := entry.1; let s := entry.2
          if p == fg then
            insertSF a d (fg.1 + 1, fg.2) ab (insertSF a d (fg.1, fg.2 + 1) bl acc)
          else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
            insertSF a d (p.1, max p.2 (fg.2 + 1)) s acc
          else
            insertSF a d (max p.1 (fg.1 + 1), p.2) s acc) acc) fg' := by
    intro L
    induction L with
    | nil =>
      intro acc S_acc _ _ _ _ hacc _
      simpa using hacc
    | cons hd tl ih =>
      intro acc S_acc hs_acc hb_acc hnd_L hsub_L hacc hdisj_L
      rcases hd with ⟨p, s⟩
      simp only [List.map_cons, List.nodup_cons] at hnd_L
      have hp_mem : (p, s) ∈ pos := hsub_L (p, s) List.mem_cons_self
      have hp_bnd : 1 ≤ s ∧ s ≤ capSF a d p.1 p.2 := hm.2.2.2.1 (p, s) hp_mem
      have hp_look : lookupSF pos p = s := lookupSF_eq_of_mem hm.2.2.1.nodup hp_mem
      have hp_card : min (Fiber r p.1 p.2).ncard (capSF a d p.1 p.2) = s := by
        rw [← hp_look]; exact hm.2.2.2.2 p.1 p.2 (by omega)
      have hdisj_hd : Disjoint S_acc (Fiber r p.1 p.2) := hdisj_L (p, s) List.mem_cons_self
      have hdisj_tl : ∀ b ∈ tl,
          Disjoint (S_acc ∪ base1Contrib r v fg fg' p) (Fiber r b.1.1 b.1.2) := by
        intro b hb
        refine Set.disjoint_union_left.mpr ⟨hdisj_L b (List.mem_cons_of_mem _ hb), ?_⟩
        have hne : p ≠ b.1 := fun heq => hnd_L.1 (heq ▸ List.mem_map_of_mem hb)
        exact (fiber_disjoint_ne hne).mono_left (base1Contrib_subset_fiber r v fg fg' p)
      have hunion_eq : S_acc ∪ ⋃ b ∈ (p, s) :: tl, base1Contrib r v fg fg' b.1 =
          (S_acc ∪ base1Contrib r v fg fg' p) ∪ ⋃ b ∈ tl, base1Contrib r v fg fg' b.1 := by
        ext u; simp [Set.mem_iUnion, or_assoc]
      rw [hunion_eq]
      simp only [List.foldl_cons]
      split_ifs with h1 h2
      · have hp : p = fg := eq_of_beq h1
        rw [hp] at hdisj_hd hdisj_tl ⊢
        have hs1 := insertSF_sorted a d (fg.1, fg.2 + 1) bl hs_acc
        have hb1 := insertSF_bounds a d (fg.1, fg.2 + 1) bl hb_acc
        have hs2 := insertSF_sorted a d (fg.1 + 1, fg.2) ab hs1
        have hb2 := insertSF_bounds a d (fg.1 + 1, fg.2) ab hb1
        have hstep1 := hins_step acc S_acc {u ∈ Fiber r fg.1 fg.2 | u < v}
          (fg.1, fg.2 + 1) bl (capSF a d fg.1 (fg.2 + 1)) hs_acc hb_acc hacc (fun heq => by
            rcases Prod.mk.inj heq with ⟨r1, r2⟩
            dsimp only [c']
            refine ⟨by rw [r1, r2], hdisj_hd.mono_right (fun _ h => h.1),
              hbl (by rw [r1, r2]; exact hpos')⟩)
        have hdisj1 : Disjoint (S_acc ∪ if (fg.1, fg.2 + 1) = fg' then
            {u ∈ Fiber r fg.1 fg.2 | u < v} else ∅) {u ∈ Fiber r fg.1 fg.2 | v < u} := by
          refine Set.disjoint_union_left.mpr ⟨hdisj_hd.mono_right (fun _ h => h.1), ?_⟩
          split_ifs
          · exact Set.disjoint_left.mpr (fun _ h1' h2' => lt_asymm h1'.2 h2'.2)
          · exact Set.disjoint_left.mpr (fun _ h => h.elim)
        have hstep2 := hins_step (insertSF a d (fg.1, fg.2 + 1) bl acc)
          (S_acc ∪ if (fg.1, fg.2 + 1) = fg' then {u ∈ Fiber r fg.1 fg.2 | u < v} else ∅)
          {u ∈ Fiber r fg.1 fg.2 | v < u}
          (fg.1 + 1, fg.2) ab (capSF a d (fg.1 + 1) fg.2) hs1 hb1 hstep1 (fun heq => by
            rcases Prod.mk.inj heq with ⟨r1, r2⟩
            dsimp only [c']
            refine ⟨by rw [r1, r2], hdisj1, hab (by rw [r1, r2]; exact hpos')⟩)
        have hset_eq : (S_acc ∪ if (fg.1, fg.2 + 1) = fg' then
              {u ∈ Fiber r fg.1 fg.2 | u < v} else ∅) ∪
            (if (fg.1 + 1, fg.2) = fg' then {u ∈ Fiber r fg.1 fg.2 | v < u} else ∅) =
            S_acc ∪ base1Contrib r v fg fg' fg := by
          simp [base1Contrib, Set.union_assoc]
        rw [hset_eq] at hstep2
        exact ih _ _ hs2 hb2 hnd_L.2 (fun b hb => hsub_L b (List.mem_cons_of_mem _ hb))
          hstep2 hdisj_tl
      · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        have hstep := hins_step acc S_acc (Fiber r p.1 p.2)
          (p.1, max p.2 (fg.2 + 1)) s (capSF a d p.1 p.2) hs_acc hb_acc hacc (fun heq => by
            rcases Prod.mk.inj heq with ⟨r1, r2⟩
            dsimp only [c']
            refine ⟨?_, hdisj_hd, by rw [hp_card, Nat.min_eq_left hp_bnd.2]⟩
            rw [← r1, ← r2]
            exact capSF_anti le_rfl (le_max_left _ _))
        have hset_eq : S_acc ∪ (if (p.1, max p.2 (fg.2 + 1)) = fg' then Fiber r p.1 p.2 else ∅) =
            S_acc ∪ base1Contrib r v fg fg' p := by
          simp [base1Contrib, hne, h2.1, h2.2]
        rw [hset_eq] at hstep
        exact ih _ _ (insertSF_sorted _ _ _ _ hs_acc) (insertSF_bounds _ _ _ _ hb_acc)
          hnd_L.2 (fun b hb => hsub_L b (List.mem_cons_of_mem _ hb)) hstep hdisj_tl
      · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h2
        have hnot : ¬ (p.1 ≤ fg.1 ∧ fg.2 ≤ p.2) := fun ⟨a1, a2⟩ => h2 a1 a2
        have hstep := hins_step acc S_acc (Fiber r p.1 p.2)
          (max p.1 (fg.1 + 1), p.2) s (capSF a d p.1 p.2) hs_acc hb_acc hacc (fun heq => by
            rcases Prod.mk.inj heq with ⟨r1, r2⟩
            dsimp only [c']
            refine ⟨?_, hdisj_hd, by rw [hp_card, Nat.min_eq_left hp_bnd.2]⟩
            rw [← r1, ← r2]
            exact capSF_anti (le_max_left _ _) le_rfl)
        have hset_eq : S_acc ∪ (if (max p.1 (fg.1 + 1), p.2) = fg' then Fiber r p.1 p.2 else ∅) =
            S_acc ∪ base1Contrib r v fg fg' p := by
          simp [base1Contrib, hne, hnot]
        rw [hset_eq] at hstep
        exact ih _ _ (insertSF_sorted _ _ _ _ hs_acc) (insertSF_bounds _ _ _ _ hb_acc)
          hnd_L.2 (fun b hb => hsub_L b (List.mem_cons_of_mem _ hb)) hstep hdisj_tl
  have hmain := hfold pos [] ∅ (by simp [SortedSF]) (by simp) hm.2.2.1.nodup (fun _ h => h)
    (by simp [lookupSF]) (fun _ _ => Set.disjoint_left.mpr (fun _ h => h.elim))
  have hfiber_eq : (∅ ∪ ⋃ b ∈ pos, base1Contrib r v fg fg' b.1) = Fiber (r ++ [v]) f' g' := by
    rw [Set.empty_union, fiber_append_eq_biUnion (fg := fg) hv fg']
    ext u
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨p, s⟩, _, hu⟩
      have hle : p.1 < f' + 1 ∧ p.2 < g' + 1 := by
        unfold base1Contrib at hu
        by_cases h1 : p = fg
        · subst h1
          simp only [↓reduceIte] at hu
          rcases hu with hL | hR
          · split_ifs at hL with heq
            · rcases Prod.mk.inj heq with ⟨r1, r2⟩; omega
            · exact hL.elim
          · split_ifs at hR with heq
            · rcases Prod.mk.inj heq with ⟨r1, r2⟩; omega
            · exact hR.elim
        · simp only [h1, ↓reduceIte] at hu
          by_cases h2 : p.1 ≤ fg.1 ∧ fg.2 ≤ p.2
          · simp only [h2, and_self, ↓reduceIte] at hu
            split_ifs at hu with heq
            · rcases Prod.mk.inj heq with ⟨r1, r2⟩; omega
            · exact hu.elim
          · simp only [h2, ↓reduceIte] at hu
            split_ifs at hu with heq
            · rcases Prod.mk.inj heq with ⟨r1, r2⟩; omega
            · exact hu.elim
      exact ⟨p, hle, hu⟩
    · rintro ⟨⟨pf, pg⟩, ⟨hp1, hp2⟩, hu⟩
      dsimp only [fg'] at hp1 hp2
      have hu_fib : u ∈ Fiber r pf pg := base1Contrib_subset_fiber r v fg fg' (pf, pg) hu
      have hp_live := hm.2.1 u hu_fib.1
      rw [hu_fib.2.1, hu_fib.2.2] at hp_live
      have hp_pos : 1 ≤ capSF a d pf pg := by
        rcases capSF_pos_iff.mp hpos' with ⟨hf', hg', hnc'⟩
        exact capSF_pos_iff.mpr ⟨hp_live.1, hp_live.2, fun ⟨h1, h2⟩ => hnc' ⟨by omega, by omega⟩⟩
      have hcard_pos : 1 ≤ (Fiber r pf pg).ncard := by
        have hne : (Fiber r pf pg).ncard ≠ 0 := fun hz =>
          Set.Nonempty.ne_empty ⟨u, hu_fib⟩ ((Set.ncard_eq_zero (Set.toFinite _)).mp hz)
        omega
      have hlook_pos : 1 ≤ lookupSF pos (pf, pg) := by
        have heq := hm.2.2.2.2 pf pg hp_pos
        omega
      exact ⟨((pf, pg), lookupSF pos (pf, pg)), mem_of_lookupSF_pos hlook_pos, hu⟩
  rwa [hfiber_eq] at hmain

private theorem isHeadSF_of_sorted_min {pos : SFPos} {fg : ℕ × ℕ} {s : ℕ}
    (hs : SortedSF pos) (hmem : (fg, s) ∈ pos)
    (hmin : ∀ b ∈ pos, b.1 ≠ fg → labelLt fg b.1 = true) :
    isHeadSF pos fg = true := by
  cases pos with
  | nil => simp at hmem
  | cons hd tl =>
    rcases hd with ⟨p, s₀⟩
    simp only [isHeadSF, beq_iff_eq]
    by_contra hne
    have hlt1 : labelLt fg p = true := hmin (p, s₀) List.mem_cons_self hne
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | htl
    · exact hne (congrArg Prod.fst heq).symm
    · simp only [SortedSF, List.map_cons, List.pairwise_cons] at hs
      have hlt2 : labelLt p fg = true := hs.1 fg (List.mem_map_of_mem htl)
      have hlt3 := labelLt_trans hlt1 hlt2
      rw [labelLt_irrefl] at hlt3
      simp at hlt3

private theorem isLastSF_of_sorted_max {pos : SFPos} {fg : ℕ × ℕ} {s : ℕ}
    (hs : SortedSF pos) (hmem : (fg, s) ∈ pos)
    (hmax : ∀ b ∈ pos, b.1 ≠ fg → labelLt b.1 fg = true) :
    isLastSF pos fg = true := by
  induction pos with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨p, s₀⟩
    cases tl with
    | nil =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      simp [isLastSF]
    | cons hd2 tl2 =>
      have hs_hd : ∀ q ∈ (hd2 :: tl2).map Prod.fst, labelLt p q = true :=
        (List.pairwise_cons.mp hs).1
      have hs_tl : SortedSF (hd2 :: tl2) := (List.pairwise_cons.mp hs).2
      rcases List.mem_cons.mp hmem with heq | htl
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hlt1 : labelLt fg hd2.1 = true := hs_hd hd2.1 List.mem_cons_self
        have hne : hd2.1 ≠ fg := Ne.symm (labelLt_ne hlt1)
        have hlt2 : labelLt hd2.1 fg = true := hmax hd2 (List.mem_cons_of_mem _ List.mem_cons_self) hne
        have hlt3 := labelLt_trans hlt1 hlt2
        rw [labelLt_irrefl] at hlt3
        simp at hlt3
      · exact ih hs_tl htl (fun b hb => hmax b (List.mem_cons_of_mem _ hb))

private theorem sorted_labelLt_of_isHeadSF {pos : SFPos} {fg : ℕ × ℕ}
    (hs : SortedSF pos) (hhead : isHeadSF pos fg = true)
    {b : (ℕ × ℕ) × ℕ} (hb : b ∈ pos) (hne : b.1 ≠ fg) :
    labelLt fg b.1 = true := by
  cases pos with
  | nil => simp [isHeadSF] at hhead
  | cons hd tl =>
    rcases hd with ⟨p, s₀⟩
    simp only [isHeadSF, beq_iff_eq] at hhead
    subst hhead
    simp only [SortedSF, List.map_cons, List.pairwise_cons] at hs
    simp only [List.mem_cons] at hb
    rcases hb with rfl | htl
    · exact absurd rfl hne
    · exact hs.1 b.1 (List.mem_map_of_mem htl)

private theorem isLastSF_mem_keys {pos : SFPos} {fg : ℕ × ℕ}
    (hlast : isLastSF pos fg = true) : fg ∈ pos.map Prod.fst := by
  induction pos with
  | nil => simp [isLastSF] at hlast
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp only [isLastSF, beq_iff_eq] at hlast
      simp [hlast]
    | cons hd2 tl2 =>
      exact List.mem_cons_of_mem _ (ih hlast)

private theorem sorted_labelLt_of_isLastSF {pos : SFPos} {fg : ℕ × ℕ}
    (hs : SortedSF pos) (hlast : isLastSF pos fg = true)
    {b : (ℕ × ℕ) × ℕ} (hb : b ∈ pos) (hne : b.1 ≠ fg) :
    labelLt b.1 fg = true := by
  induction pos with
  | nil => simp [isLastSF] at hlast
  | cons hd tl ih =>
    rcases hd with ⟨p, s₀⟩
    cases tl with
    | nil =>
      simp only [isLastSF, beq_iff_eq] at hlast
      simp only [List.mem_singleton] at hb
      subst hb
      exact absurd hlast hne
    | cons hd2 tl2 =>
      have hs_hd : ∀ q ∈ (hd2 :: tl2).map Prod.fst, labelLt p q = true :=
        (List.pairwise_cons.mp hs).1
      have hs_tl : SortedSF (hd2 :: tl2) := (List.pairwise_cons.mp hs).2
      change isLastSF (hd2 :: tl2) fg = true at hlast
      rcases List.mem_cons.mp hb with rfl | htl
      · exact hs_hd fg (isLastSF_mem_keys hlast)
      · exact ih hs_tl hlast htl

/-- Forward bisimulation for `SharpFin` (`3 ≤ a`, `3 ≤ d`, `Fintype.card α ≥ (a - 1) * (d - 1) + 1`,
`r.Nodup`): every move `v ∉ r` from a `MatchesSharpFin` position either immediately hands the
opponent a winning terminal move (`NormalWin`), or lands in `allSFMoves a d pos` preserving
`MatchesSharpFin`. -/
theorem matchesSharpFin_forward {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
    (hcard : (a - 1) * (d - 1) + 1 ≤ Fintype.card α)
    {r : List α} {pos : SFPos} (hnd : r.Nodup) (hm : MatchesSharpFin a d r pos)
    {v : α} (hv : v ∉ r) :
    NormalWin a d (r ++ [v]) ∨
    ∃ pos' ∈ allSFMoves a d pos, MatchesSharpFin a d (r ++ [v]) pos' := by
  have hlive_v := hm.2.1 v hv
  let f := incEnd r v
  let g := decEnd r v
  have hv_fib : v ∈ Fiber r f g := ⟨hv, rfl, rfl⟩
  have hnt' := matchesSharpFin_not_terminal_step hm hv
  by_cases hcorner : f + 2 = a ∧ g + 2 = d
  · -- Playing in `(a - 2, d - 2)`: ANY other unused card gives the opponent an immediate win!
    left
    obtain ⟨u, hu⟩ := matchesSharpFin_exists_second_unused (by omega) (by omega) hcard hnd hm hv
    have huv_ne : u ≠ v := fun h => hu (List.mem_append_right r (by simp [h]))
    rcases lt_or_gt_of_ne huv_ne with huv | hvu
    · refine NormalWin.term u hu (Or.inr ?_)
      rw [hasDecRun_append_singleton_iff]
      right
      rw [decEnd_append_singleton]; simp only [huv, ↓reduceIte]
      have : g + 1 ≤ max (decEnd r u) (decEnd r v + 1) := le_max_right _ _
      omega
    · refine NormalWin.term u hu (Or.inl ?_)
      rw [hasIncRun_append_singleton_iff]
      right
      rw [incEnd_append_singleton]; simp only [hvu, ↓reduceIte]
      have : f + 1 ≤ max (incEnd r u) (incEnd r v + 1) := le_max_right _ _
      omega
  · -- `1 ≤ capSF a d f g`, so `(f, g)` is tracked in `pos`!
    have hpos_fg : 1 ≤ capSF a d f g := capSF_pos_iff.mpr ⟨hlive_v.1, hlive_v.2, hcorner⟩
    have hcard_v : 1 ≤ (Fiber r f g).ncard := by
      have hne : (Fiber r f g).ncard ≠ 0 := fun hz =>
        Set.Nonempty.ne_empty ⟨v, hv_fib⟩ ((Set.ncard_eq_zero (Set.toFinite _)).mp hz)
      omega
    set s := lookupSF pos (f, g)
    have hmin_s : min (Fiber r f g).ncard (capSF a d f g) = s := hm.2.2.2.2 f g hpos_fg
    have hs_pos : 1 ≤ s := by omega
    have hmem_pos : ((f, g), s) ∈ pos := mem_of_lookupSF_pos hs_pos
    have hfin_fg : (Fiber r f g).Finite := Set.toFinite _
    have hsum := finite_split_card hfin_fg hv_fib
    set cL := capSF a d f (g + 1)
    set cR := capSF a d (f + 1) g
    have hrec : capSF a d f g = cL + cR + 1 := by
      have := capSF_recurrence hpos_fg
      dsimp only [cL, cR]; omega
    by_cases hg_top : g + 2 = d
    · -- Top boundary `g = d - 2`, `f + 2 < a`: safe iff no unused card `< v`
      by_cases hex : ∃ u : α, u ∉ r ++ [v] ∧ u < v
      · left
        rcases hex with ⟨u, hu, huv⟩
        refine NormalWin.term u hu (Or.inr ?_)
        rw [hasDecRun_append_singleton_iff]; right
        rw [decEnd_append_singleton]; simp only [huv, ↓reduceIte]
        have : g + 1 ≤ max (decEnd r u) (decEnd r v + 1) := le_max_right _ _
        omega
      · right
        push Not at hex
        have hno_lt : ∀ u : α, u ∉ r ++ [v] → v < u := fun u hu =>
          lt_of_le_of_ne (hex u hu) (fun heq => hu (by simp [heq]))
        have hsafe' : ∀ u : α, u ∉ r ++ [v] →
            incEnd (r ++ [v]) u + 1 < a ∧ decEnd (r ++ [v]) u + 1 < d := by
          intro u hu
          have hvu := hno_lt u hu
          have hu_live := hm.2.1 u (fun h => hu (List.mem_append_left [v] h))
          rw [incEnd_append_singleton, decEnd_append_singleton]
          simp only [hvu, not_lt.mpr (le_of_lt hvu), ↓reduceIte]
          omega
        have hhead : isHeadSF pos (f, g) = true := by
          refine isHeadSF_of_sorted_min hm.2.2.1 hmem_pos (fun b hb hne => ?_)
          rcases b with ⟨⟨bf, bg⟩, bs⟩
          dsimp only at hne ⊢
          have hb_bnd := hm.2.2.2.1 ((bf, bg), bs) hb
          dsimp only at hb_bnd
          have hb_look := lookupSF_eq_of_mem hm.2.2.1.nodup hb
          have hb_min := hm.2.2.2.2 bf bg (by omega)
          have hb_ne : (Fiber r bf bg).Nonempty :=
            Set.nonempty_of_ncard_ne_zero (by omega)
          rcases hb_ne with ⟨u, hu_fib⟩
          have hu_not : u ∉ r ++ [v] := by
            simp only [List.mem_append, List.mem_singleton, not_or]
            refine ⟨hu_fib.1, fun heq => hne ?_⟩
            subst heq
            exact Prod.ext (hu_fib.2.1.symm.trans hv_fib.2.1) (hu_fib.2.2.symm.trans hv_fib.2.2)
          have hvu := hno_lt u hu_not
          have hord := (fiber_lt_iff hv_fib hu_fib (Ne.symm hne)).mp hvu
          simp only [labelLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          by_cases hf_eq : f = bf
          · right
            refine ⟨hf_eq, ?_⟩
            have : bg ≠ g := fun h => hne (Prod.ext hf_eq.symm h)
            omega
          · left; omega
        have hemp_lt : {u ∈ Fiber r f g | u < v} = ∅ := by
          ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hu huv
          have hu_not : u ∉ r ++ [v] := by
            simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hu.1, ne_of_lt huv⟩
          exact lt_asymm huv (hno_lt u hu_not)
        have hcL0 : cL = 0 := capSF_dead (by omega)
        rw [hemp_lt, Set.ncard_empty] at hsum
        have hbl : 1 ≤ cL → min {u ∈ Fiber r f g | u < v}.ncard cL = min 0 cL := by omega
        have hab : 1 ≤ cR →
            min {u ∈ Fiber r f g | v < u}.ncard cR = min (min (s - 1) cR) cR := by omega
        have hbeq_g : (g + 2 == d) = true := beq_iff_eq.mpr hg_top
        refine ⟨stepSF a d pos (f, g) 0 (min (s - 1) cR), ?_,
          matchesSharpFin_stepSF hm hv_fib hnt' hsafe' hbl hab⟩
        apply mem_allSFMoves hm.2.2.1.nodup hmem_pos
        simp [sfSplits, hbeq_g, hhead, cR]
    · by_cases hf_top : f + 2 = a
      · -- Right boundary `f = a - 2`, `g + 2 < d`: safe iff no unused card `> v`
        by_cases hex : ∃ u : α, u ∉ r ++ [v] ∧ v < u
        · left
          rcases hex with ⟨u, hu, hvu⟩
          refine NormalWin.term u hu (Or.inl ?_)
          rw [hasIncRun_append_singleton_iff]; right
          rw [incEnd_append_singleton]; simp only [hvu, ↓reduceIte]
          have : f + 1 ≤ max (incEnd r u) (incEnd r v + 1) := le_max_right _ _
          omega
        · right
          push Not at hex
          have hno_gt : ∀ u : α, u ∉ r ++ [v] → u < v := fun u hu =>
            lt_of_le_of_ne (hex u hu) (fun heq => hu (by simp [heq]))
          have hsafe' : ∀ u : α, u ∉ r ++ [v] →
              incEnd (r ++ [v]) u + 1 < a ∧ decEnd (r ++ [v]) u + 1 < d := by
            intro u hu
            have huv := hno_gt u hu
            have hu_live := hm.2.1 u (fun h => hu (List.mem_append_left [v] h))
            rw [incEnd_append_singleton, decEnd_append_singleton]
            simp only [huv, not_lt.mpr (le_of_lt huv), ↓reduceIte]
            omega
          have hlast : isLastSF pos (f, g) = true := by
            refine isLastSF_of_sorted_max hm.2.2.1 hmem_pos (fun b hb hne => ?_)
            rcases b with ⟨⟨bf, bg⟩, bs⟩
            dsimp only at hne ⊢
            have hb_bnd := hm.2.2.2.1 ((bf, bg), bs) hb
            dsimp only at hb_bnd
            have hb_look := lookupSF_eq_of_mem hm.2.2.1.nodup hb
            have hb_min := hm.2.2.2.2 bf bg (by omega)
            have hb_ne : (Fiber r bf bg).Nonempty :=
              Set.nonempty_of_ncard_ne_zero (by omega)
            rcases hb_ne with ⟨u, hu_fib⟩
            have hu_not : u ∉ r ++ [v] := by
              simp only [List.mem_append, List.mem_singleton, not_or]
              refine ⟨hu_fib.1, fun heq => hne ?_⟩
              subst heq
              exact Prod.ext (hu_fib.2.1.symm.trans hv_fib.2.1) (hu_fib.2.2.symm.trans hv_fib.2.2)
            have huv := hno_gt u hu_not
            have hord := (fiber_lt_iff hu_fib hv_fib hne).mp huv
            simp only [labelLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            by_cases hf_eq : bf = f
            · right
              refine ⟨hf_eq, ?_⟩
              have : bg ≠ g := fun h => hne (Prod.ext hf_eq h)
              omega
            · left; omega
          have hemp_gt : {u ∈ Fiber r f g | v < u} = ∅ := by
            ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hu hvu
            have hu_not : u ∉ r ++ [v] := by
              simp only [List.mem_append, List.mem_singleton, not_or]
              exact ⟨hu.1, ne_of_gt hvu⟩
            exact lt_asymm hvu (hno_gt u hu_not)
          have hcR0 : cR = 0 := capSF_dead (by omega)
          rw [hemp_gt, Set.ncard_empty] at hsum
          have hbl : 1 ≤ cL →
              min {u ∈ Fiber r f g | u < v}.ncard cL = min (min (s - 1) cL) cL := by omega
          have hab : 1 ≤ cR → min {u ∈ Fiber r f g | v < u}.ncard cR = min 0 cR := by omega
          have hg_ne : (g + 2 == d) = false := beq_false_of_ne hg_top
          have hbeq_f : (f + 2 == a) = true := beq_iff_eq.mpr hf_top
          refine ⟨stepSF a d pos (f, g) (min (s - 1) cL) 0, ?_,
            matchesSharpFin_stepSF hm hv_fib hnt' hsafe' hbl hab⟩
          apply mem_allSFMoves hm.2.2.1.nodup hmem_pos
          simp [sfSplits, hg_ne, hbeq_f, hlast, cL]
      · -- Interior `f + 2 < a ∧ g + 2 < d`: every card preserves safety!
        right
        have hsafe' : ∀ u : α, u ∉ r ++ [v] →
            incEnd (r ++ [v]) u + 1 < a ∧ decEnd (r ++ [v]) u + 1 < d := by
          intro u hu
          have hu_live := hm.2.1 u (fun h => hu (List.mem_append_left [v] h))
          rw [incEnd_append_singleton, decEnd_append_singleton]
          split_ifs <;> omega
        set i := {u ∈ Fiber r f g | u < v}.ncard
        set j := {u ∈ Fiber r f g | v < u}.ncard
        have hex : ∃ i' < s, min i' cL = min i cL ∧ min (s - 1 - i') cR = min j cR := by
          by_cases hlt : (Fiber r f g).ncard < cL + cR + 1
          · have hs_eq : s = (Fiber r f g).ncard := by omega
            exact ⟨i, by omega, rfl, by congr 1; omega⟩
          · have hs_eq : s = cL + cR + 1 := by omega
            by_cases hi : i < cL
            · exact ⟨i, by omega, rfl, by omega⟩
            · by_cases hj : j < cR
              · exact ⟨s - 1 - j, by omega, by omega, by omega⟩
              · exact ⟨cL, by omega, by omega, by omega⟩
        rcases hex with ⟨i', hi', h1, h2⟩
        have hbl : 1 ≤ cL → min i cL = min (min i' cL) cL := by omega
        have hab : 1 ≤ cR → min j cR = min (min (s - 1 - i') cR) cR := by omega
        have hg_ne : (g + 2 == d) = false := beq_false_of_ne hg_top
        have hf_ne : (f + 2 == a) = false := beq_false_of_ne hf_top
        refine ⟨stepSF a d pos (f, g) (min i' cL) (min (s - 1 - i') cR), ?_,
          matchesSharpFin_stepSF hm hv_fib hnt' hsafe' hbl hab⟩
        apply mem_allSFMoves hm.2.2.1.nodup hmem_pos
        simp only [sfSplits, hg_ne, hf_ne, Bool.false_eq_true, ↓reduceIte, List.mem_map,
          List.mem_range]
        exact ⟨i', hi', rfl⟩

/-- Backward bisimulation for `SharpFin` (`3 ≤ a`, `3 ≤ d`) from a `MatchesSharpFin` position: any
split `(bl, ab)` in `sfSplits` of a block present in `pos` at label `fg` is realized by a concrete
card `v ∉ r` that does not terminate immediately and preserves `MatchesSharpFin`. -/
theorem matchesSharpFin_backward {a d : ℕ} (_ha : 3 ≤ a) (_hd : 3 ≤ d)
    {r : List α} {pos : SFPos} (hm : MatchesSharpFin a d r pos)
    {fg : ℕ × ℕ} {s bl ab : ℕ}
    (hs_eq : lookupSF pos fg = s) (hs_pos : 1 ≤ s)
    (hsp : (bl, ab) ∈ sfSplits a d (isHeadSF pos fg) (isLastSF pos fg) fg s) :
    ∃ v : α, v ∉ r ∧ ¬ IsTerminal a d (r ++ [v]) ∧
      MatchesSharpFin a d (r ++ [v]) (stepSF a d pos fg bl ab) := by
  have hmem_pos : (fg, s) ∈ pos := by
    rw [← hs_eq]; exact mem_of_lookupSF_pos (by omega)
  have hs_bnd := hm.2.2.2.1 (fg, s) hmem_pos
  dsimp only at hs_bnd
  have hpos_fg : 1 ≤ capSF a d fg.1 fg.2 := by omega
  have hlive_fg := capSF_pos_iff.mp hpos_fg
  have hmin_s : min (Fiber r fg.1 fg.2).ncard (capSF a d fg.1 fg.2) = s := by
    rw [← hs_eq]; exact hm.2.2.2.2 fg.1 fg.2 hpos_fg
  have hfin_fg : (Fiber r fg.1 fg.2).Finite := Set.toFinite _
  set cL := capSF a d fg.1 (fg.2 + 1)
  set cR := capSF a d (fg.1 + 1) fg.2
  have hrec : capSF a d fg.1 fg.2 = cL + cR + 1 := by
    have := capSF_recurrence hpos_fg
    dsimp only [cL, cR]; omega
  by_cases hg_top : fg.2 + 2 = d
  · -- Top boundary `fg.2 = d - 2`: pick the minimum card of `Fiber r fg.1 fg.2`
    have hbeq_g : (fg.2 + 2 == d) = true := beq_iff_eq.mpr hg_top
    simp only [sfSplits, hbeq_g, ↓reduceIte] at hsp
    have hhead : isHeadSF pos fg = true := by
      by_contra hnot
      have hf' : isHeadSF pos fg = false := by cases h' : isHeadSF pos fg <;> simp_all
      rw [hf'] at hsp; simp at hsp
    simp only [hhead, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    obtain ⟨v, hv_fib, hlt_card, hgt_card⟩ :=
      exists_ith_of_finite hfin_fg (i := 0) (by omega)
    have hemp_lt : {u ∈ Fiber r fg.1 fg.2 | u < v} = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp hlt_card
    have hno_below : ∀ u : α, u ∉ r ++ [v] → v < u := by
      intro u hu
      have hu_r : u ∉ r := fun h => hu (List.mem_append_left [v] h)
      have huv_ne : u ≠ v := fun h => hu (List.mem_append_right r (by simp [h]))
      by_contra hle
      have huv : u < v := lt_of_le_of_ne (le_of_not_gt hle) huv_ne
      have hu_live := hm.2.1 u hu_r
      have hfu : incEnd r u ≤ fg.1 := by
        have := incEnd_mono_card (r := r) (le_of_lt huv)
        rw [hv_fib.2.1] at this; exact this
      have hgu : fg.2 ≤ decEnd r u := by
        have := decEnd_anti_card (r := r) (le_of_lt huv)
        rw [hv_fib.2.2] at this; exact this
      have hu_fib : u ∈ Fiber r (incEnd r u) (decEnd r u) := ⟨hu_r, rfl, rfl⟩
      by_cases heq : (incEnd r u, decEnd r u) = fg
      · rcases Prod.mk.inj heq with ⟨rf, rg⟩
        have : u ∈ {w ∈ Fiber r fg.1 fg.2 | w < v} := ⟨⟨hu_r, rf, rg⟩, huv⟩
        rw [hemp_lt] at this; exact this
      · have hu_pos : 1 ≤ capSF a d (incEnd r u) (decEnd r u) :=
          capSF_pos_iff.mpr ⟨hu_live.1, hu_live.2, by omega⟩
        have hu_card : 1 ≤ (Fiber r (incEnd r u) (decEnd r u)).ncard := by
          have hne : (Fiber r (incEnd r u) (decEnd r u)).ncard ≠ 0 := fun hz =>
            Set.Nonempty.ne_empty ⟨u, hu_fib⟩ ((Set.ncard_eq_zero (Set.toFinite _)).mp hz)
          omega
        have hu_look : 1 ≤ lookupSF pos (incEnd r u, decEnd r u) := by
          have := hm.2.2.2.2 (incEnd r u) (decEnd r u) hu_pos; omega
        have hu_mem : ((incEnd r u, decEnd r u), lookupSF pos (incEnd r u, decEnd r u)) ∈ pos :=
          mem_of_lookupSF_pos hu_look
        have hlt_lab := sorted_labelLt_of_isHeadSF hm.2.2.1 hhead hu_mem heq
        simp only [labelLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hlt_lab
        omega
    have hsafe' : ∀ u : α, u ∉ r ++ [v] →
        incEnd (r ++ [v]) u + 1 < a ∧ decEnd (r ++ [v]) u + 1 < d := by
      intro u hu
      have hvu := hno_below u hu
      have hu_live := hm.2.1 u (fun h => hu (List.mem_append_left [v] h))
      rw [incEnd_append_singleton, decEnd_append_singleton, hv_fib.2.1]
      simp only [hvu, not_lt.mpr (le_of_lt hvu), ↓reduceIte]
      omega
    have hcL0 : cL = 0 := capSF_dead (by omega)
    have hbl : 1 ≤ cL → min {u ∈ Fiber r fg.1 fg.2 | u < v}.ncard cL = min 0 cL := by omega
    have hab : 1 ≤ cR →
        min {u ∈ Fiber r fg.1 fg.2 | v < u}.ncard cR = min (min (s - 1) cR) cR := by omega
    exact ⟨v, hv_fib.1, matchesSharpFin_not_terminal_step hm hv_fib.1,
      matchesSharpFin_stepSF hm hv_fib (matchesSharpFin_not_terminal_step hm hv_fib.1)
        hsafe' hbl hab⟩
  · by_cases hf_top : fg.1 + 2 = a
    · -- Right boundary `fg.1 = a - 2`: pick the maximum card of `Fiber r fg.1 fg.2`
      have hbeq_g : (fg.2 + 2 == d) = false := beq_false_of_ne hg_top
      have hbeq_f : (fg.1 + 2 == a) = true := beq_iff_eq.mpr hf_top
      simp only [sfSplits, hbeq_g, hbeq_f, Bool.false_eq_true, ↓reduceIte] at hsp
      have hlast : isLastSF pos fg = true := by
        by_contra hnot
        have hf' : isLastSF pos fg = false := by cases h' : isLastSF pos fg <;> simp_all
        rw [hf'] at hsp; simp at hsp
      simp only [hlast, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl⟩
      obtain ⟨v, hv_fib, hlt_card, hgt_card⟩ :=
        exists_ith_of_finite hfin_fg (i := (Fiber r fg.1 fg.2).ncard - 1) (by omega)
      have hemp_gt : {u ∈ Fiber r fg.1 fg.2 | v < u} = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
      have hno_above : ∀ u : α, u ∉ r ++ [v] → u < v := by
        intro u hu
        have hu_r : u ∉ r := fun h => hu (List.mem_append_left [v] h)
        have huv_ne : u ≠ v := fun h => hu (List.mem_append_right r (by simp [h]))
        by_contra hle
        have hvu : v < u := lt_of_le_of_ne (le_of_not_gt hle) (Ne.symm huv_ne)
        have hu_live := hm.2.1 u hu_r
        have hfu : fg.1 ≤ incEnd r u := by
          have := incEnd_mono_card (r := r) (le_of_lt hvu)
          rw [hv_fib.2.1] at this; exact this
        have hgu : decEnd r u ≤ fg.2 := by
          have := decEnd_anti_card (r := r) (le_of_lt hvu)
          rw [hv_fib.2.2] at this; exact this
        have hu_fib : u ∈ Fiber r (incEnd r u) (decEnd r u) := ⟨hu_r, rfl, rfl⟩
        by_cases heq : (incEnd r u, decEnd r u) = fg
        · rcases Prod.mk.inj heq with ⟨rf, rg⟩
          have : u ∈ {w ∈ Fiber r fg.1 fg.2 | v < w} := ⟨⟨hu_r, rf, rg⟩, hvu⟩
          rw [hemp_gt] at this; exact this
        · have hu_pos : 1 ≤ capSF a d (incEnd r u) (decEnd r u) :=
            capSF_pos_iff.mpr ⟨hu_live.1, hu_live.2, by omega⟩
          have hu_card : 1 ≤ (Fiber r (incEnd r u) (decEnd r u)).ncard := by
            have hne : (Fiber r (incEnd r u) (decEnd r u)).ncard ≠ 0 := fun hz =>
              Set.Nonempty.ne_empty ⟨u, hu_fib⟩ ((Set.ncard_eq_zero (Set.toFinite _)).mp hz)
            omega
          have hu_look : 1 ≤ lookupSF pos (incEnd r u, decEnd r u) := by
            have := hm.2.2.2.2 (incEnd r u) (decEnd r u) hu_pos; omega
          have hu_mem : ((incEnd r u, decEnd r u), lookupSF pos (incEnd r u, decEnd r u)) ∈ pos :=
            mem_of_lookupSF_pos hu_look
          have hlt_lab := sorted_labelLt_of_isLastSF hm.2.2.1 hlast hu_mem heq
          simp only [labelLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq] at hlt_lab
          omega
      have hsafe' : ∀ u : α, u ∉ r ++ [v] →
          incEnd (r ++ [v]) u + 1 < a ∧ decEnd (r ++ [v]) u + 1 < d := by
        intro u hu
        have huv := hno_above u hu
        have hu_live := hm.2.1 u (fun h => hu (List.mem_append_left [v] h))
        rw [incEnd_append_singleton, decEnd_append_singleton, hv_fib.2.2]
        simp only [huv, not_lt.mpr (le_of_lt huv), ↓reduceIte]
        omega
      have hcR0 : cR = 0 := capSF_dead (by omega)
      have hbl : 1 ≤ cL →
          min {u ∈ Fiber r fg.1 fg.2 | u < v}.ncard cL = min (min (s - 1) cL) cL := by omega
      have hab : 1 ≤ cR → min {u ∈ Fiber r fg.1 fg.2 | v < u}.ncard cR = min 0 cR := by omega
      exact ⟨v, hv_fib.1, matchesSharpFin_not_terminal_step hm hv_fib.1,
        matchesSharpFin_stepSF hm hv_fib (matchesSharpFin_not_terminal_step hm hv_fib.1)
          hsafe' hbl hab⟩
    · -- Interior `fg.1 + 2 < a ∧ fg.2 + 2 < d`: pick `idx` realizing `(bl, ab)`!
      have hbeq_g : (fg.2 + 2 == d) = false := beq_false_of_ne hg_top
      have hbeq_f : (fg.1 + 2 == a) = false := beq_false_of_ne hf_top
      simp only [sfSplits, hbeq_g, hbeq_f, Bool.false_eq_true, ↓reduceIte,
        List.mem_map, List.mem_range, Prod.mk.injEq] at hsp
      rcases hsp with ⟨i, hi, rfl, rfl⟩
      have hex_idx : ∃ idx < (Fiber r fg.1 fg.2).ncard,
          min idx cL = min i cL ∧
          min ((Fiber r fg.1 fg.2).ncard - 1 - idx) cR = min (s - 1 - i) cR := by
        by_cases hlt : (Fiber r fg.1 fg.2).ncard ≤ s
        · exact ⟨i, by omega, rfl, by congr 1; omega⟩
        · have hs_eq' : s = cL + cR + 1 := by omega
          by_cases hil : i ≤ cL
          · exact ⟨i, by omega, rfl, by omega⟩
          · exact ⟨(Fiber r fg.1 fg.2).ncard - 1 - (s - 1 - i), by omega, by omega, by omega⟩
      rcases hex_idx with ⟨idx, hidx, h1, h2⟩
      obtain ⟨v, hv_fib, hlt_card, hgt_card⟩ := exists_ith_of_finite hfin_fg hidx
      have hsafe' : ∀ u : α, u ∉ r ++ [v] →
          incEnd (r ++ [v]) u + 1 < a ∧ decEnd (r ++ [v]) u + 1 < d := by
        intro u hu
        have hu_live := hm.2.1 u (fun h => hu (List.mem_append_left [v] h))
        rw [incEnd_append_singleton, decEnd_append_singleton, hv_fib.2.1, hv_fib.2.2]
        split_ifs <;> omega
      have hbl : 1 ≤ cL →
          min {u ∈ Fiber r fg.1 fg.2 | u < v}.ncard cL = min (min i cL) cL := by omega
      have hab : 1 ≤ cR →
          min {u ∈ Fiber r fg.1 fg.2 | v < u}.ncard cR = min (min (s - 1 - i) cR) cR := by omega
      exact ⟨v, hv_fib.1, matchesSharpFin_not_terminal_step hm hv_fib.1,
        matchesSharpFin_stepSF hm hv_fib (matchesSharpFin_not_terminal_step hm hv_fib.1)
          hsafe' hbl hab⟩

/-- Pure-kernel soundness of a sharded `P`-only `SharpFin` certificate for normal play
`(a, d)` (`3 ≤ a`, `3 ≤ d`) on any finite linear order `α` with
`Fintype.card α ≥ (a - 1) * (d - 1) + 1`. -/
theorem pOnlySF_sound {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
    (hcard : (a - 1) * (d - 1) + 1 ≤ Fintype.card α)
    {pTable : BinTree SFPos}
    (hall : ∀ i pos, pTable.get? i = some pos →
      ∃ ws, checkPNodeSF a d pTable pos ws = true) :
    ∀ k : ℕ, ∀ r : List α, r.Nodup →
      (a - 1) * (d - 1) + 1 - r.length ≤ k →
      ∀ i pos, pTable.get? i = some pos → MatchesSharpFin a d r pos → NormalLoss a d r := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r hnd hlen i pos hget hm
    obtain ⟨ws, hws⟩ := hall i pos hget
    have hr_le : r.length ≤ (a - 1) * (d - 1) := by
      by_contra hgt
      exact hm.1 (erdos_szekeres_run (by omega) (by omega) hnd (by omega))
    obtain ⟨x₀, hx₀⟩ := exists_notMem_of_length_lt_card (by omega : r.length < Fintype.card α)
    refine NormalLoss.mk ⟨x₀, hx₀⟩
      (fun v hv => matchesSharpFin_not_terminal_step hm hv) (fun v hv => ?_)
    rcases matchesSharpFin_forward ha hd hcard hnd hm hv with hwin | ⟨q, hq_mem, hm1⟩
    · exact hwin
    · have hq_dedup : q ∈ dedupList (allSFMoves a d pos) := mem_dedupList hq_mem
      obtain ⟨w, hw⟩ := checkSFReplies_spec hws hq_dedup
      unfold checkSFReply at hw
      dsimp only at hw
      set dec := decodeMoveSF w
      set fg := dec.1
      set bl := dec.2.1
      set ab := dec.2.2.1
      set targetP := dec.2.2.2
      by_cases hs0 : lookupSF q fg = 0
      · simp [hs0] at hw
      · have hs_beq : (lookupSF q fg == 0) = false := beq_false_of_ne hs0
        simp only [hs_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          List.contains_eq_mem, decide_eq_true_eq] at hw
        rcases hw with ⟨hsp, ht_match⟩
        cases hgetp : pTable.get? targetP with
        | none => simp [hgetp] at ht_match
        | some ppos =>
          simp only [hgetp, beq_iff_eq] at ht_match
          obtain ⟨u, hu, hnt2, hm2⟩ :=
            matchesSharpFin_backward ha hd hm1 rfl (by omega) hsp
          rw [ht_match] at hm2
          have hnd1 : (r ++ [v]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnd, List.nodup_singleton v, fun y hy z hz => by
              simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
          have hnd2 : ((r ++ [v]) ++ [u]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnd1, List.nodup_singleton u, fun y hy z hz => by
              simp only [List.mem_singleton] at hz; subst hz; exact fun h => hu (h ▸ hy)⟩
          have hlen2 : ((r ++ [v]) ++ [u]).length ≤ (a - 1) * (d - 1) := by
            by_contra hgt
            exact hnt2 (erdos_szekeres_run (by omega) (by omega) hnd2 (by omega))
          have hlt_k : (a - 1) * (d - 1) + 1 - ((r ++ [v]) ++ [u]).length < k := by
            simp only [List.length_append, List.length_singleton] at hlen2 hlen ⊢
            omega
          exact NormalWin.step u hu hnt2
            (ih _ hlt_k ((r ++ [v]) ++ [u]) hnd2 le_rfl targetP ppos hgetp hm2)

theorem pOnlySF_loss {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
    (hcard : (a - 1) * (d - 1) + 1 ≤ Fintype.card α)
    {pTable : BinTree SFPos} {wTree : BinTree (List ℕ)}
    (hcert : checkPTreeSF a d pTable pTable wTree = true)
    {r : List α} (hnd : r.Nodup) {idx : ℕ} {pos : SFPos}
    (hget : pTable.get? idx = some pos) (hm : MatchesSharpFin a d r pos) :
    NormalLoss a d r :=
  pOnlySF_sound ha hd hcard (fun _ _ hg => checkPTreeSF_get? hcert hg)
    ((a - 1) * (d - 1) + 1 - r.length) r hnd le_rfl idx pos hget hm

theorem pOnlySF_win {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
    (hcard : (a - 1) * (d - 1) + 1 ≤ Fintype.card α)
    {pTable : BinTree SFPos} {wTree : BinTree (List ℕ)}
    (hcert : checkPTreeSF a d pTable pTable wTree = true)
    {r : List α} (hnd : r.Nodup) {rootPos : SFPos} (hm : MatchesSharpFin a d r rootPos)
    {w : ℕ} (hw : checkSFReply a d pTable rootPos w = true) :
    NormalWin a d r := by
  unfold checkSFReply at hw
  dsimp only at hw
  set dec := decodeMoveSF w
  set fg := dec.1
  set bl := dec.2.1
  set ab := dec.2.2.1
  set targetP := dec.2.2.2
  by_cases hs0 : lookupSF rootPos fg = 0
  · simp [hs0] at hw
  · have hs_beq : (lookupSF rootPos fg == 0) = false := beq_false_of_ne hs0
    simp only [hs_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      List.contains_eq_mem, decide_eq_true_eq] at hw
    rcases hw with ⟨hsp, ht_match⟩
    cases hgetp : pTable.get? targetP with
    | none => simp [hgetp] at ht_match
    | some ppos =>
      simp only [hgetp, beq_iff_eq] at ht_match
      obtain ⟨v, hv, hnt1, hm1⟩ := matchesSharpFin_backward ha hd hm rfl (by omega) hsp
      rw [ht_match] at hm1
      have hnd1 : (r ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton v, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
      exact NormalWin.step v hv hnt1 (pOnlySF_loss ha hd hcard hcert hnd1 hgetp hm1)

end SharpFinBisim

/-! ### 4. Empty-Row `SharpFin` Realization on `Fin n` -/

theorem matchesSharpFin_nil_fin {a d n : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d) (hn : 1 ≤ n) :
    MatchesSharpFin a d ([] : List (Fin n)) [((0, 0), min n (capSF a d 0 0))] := by
  have hc : 1 ≤ capSF a d 0 0 := capSF_pos_iff.mpr ⟨by omega, by omega, by omega⟩
  refine ⟨not_isTerminal_nil (by omega) (by omega), ?_, by simp [SortedSF], ?_, ?_⟩
  · intro u _; rw [incEnd_nil, decEnd_nil]; omega
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨by omega, Nat.min_le_right _ _⟩
  · intro f g _
    by_cases h0 : f = 0 ∧ g = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [lookupSF, beq_self_eq_true, ↓reduceIte]
      have hfib : Fiber ([] : List (Fin n)) 0 0 = Set.univ := by
        ext x; simp [Fiber, incEnd_nil, decEnd_nil]
      rw [hfib, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    · have hne : (0, 0) ≠ (f, g) := fun h => h0 (by
        rcases Prod.mk.inj h with ⟨r1, r2⟩; exact ⟨r1.symm, r2.symm⟩)
      simp only [lookupSF, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      have hemp : Fiber ([] : List (Fin n)) f g = ∅ := by
        ext x
        simp only [Fiber, Set.mem_ofPred_eq, incEnd_nil, decEnd_nil, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨_, h1, h2⟩
        exact h0 ⟨h1.symm, h2.symm⟩
      rw [hemp, Set.ncard_empty]
      simp

theorem matchesSharpFin_nil_fin_ge {a d n : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
    (hn : capSF a d 0 0 ≤ n) :
    MatchesSharpFin a d ([] : List (Fin n)) [((0, 0), capSF a d 0 0)] := by
  have hc : 1 ≤ capSF a d 0 0 := capSF_pos_iff.mpr ⟨by omega, by omega, by omega⟩
  have hm := matchesSharpFin_nil_fin (a := a) (d := d) (n := n) ha hd (by omega)
  rwa [Nat.min_eq_right hn] at hm

end RunGameZ
