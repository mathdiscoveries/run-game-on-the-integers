/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.DenseGame
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic

/-!
# Exact Block-Label Bisimulation for Locally Finite Linear Orders (`ℤ` and `ℕ`)

Formalizes the exact capped block-label abstraction of the misère run game
for any nonempty locally finite linear order (covering both `ℤ` and `ℕ`) —
unconditionally, with zero unproved cap assumptions.

Key components:
- `cap a d f g := Nat.choose ((a - f - 1) + (d - g - 1)) (a - f - 1) - 1` on live
  labels (`f + 1 < a ∧ g + 1 < d`), `0` on dead labels. Proves `cap_recurrence`
  `cap a d f g = cap a d (f + 1) g + cap a d f (g + 1) + 1` on live labels (`f + 1 < a`,
  `g + 1 < d`) and monotonicity `cap_anti`.
- `BlockSize` (`fin n`, `lowInf`, `highInf`, `bothInf`), `BlockPos`, `insertBlock`,
  `splits`, `stepBlock`, `allBlockMoves`, `BlockCert`, `checkBlockCert`.
- `SizeMatches` and `Matches`: exact relational invariant connecting a concrete
  row `r : List α` to its canonical `BlockPos`, proved closed under disjoint unions
  (`SizeMatches.union`), under each safe append of an unused card to a nonterminal row, the new
  row being nonterminal too (`matches_append_forward`), and under each admissible split of a
  block present in the position matched by a nonterminal row (`matches_append_backward`).
- `blockCert_sound`: pure-kernel soundness of any verified `BlockCert` (`1 ≤ a`, `1 ≤ d`,
  nonterminal `Nodup` rows), proved by Erdős–Szekeres strong induction.
- `matches_nil_int` and `matches_nil_nat`: initial empty-row realizations (for `2 ≤ a`,
  `2 ≤ d`) on `ℤ` (`[((0, 0), .bothInf)]`) and `ℕ` (`[((0, 0), .highInf)]`).
-/

@[expose] public section

namespace RunGameZ

/-! ### Exact Cap Function -/

/-- Sharp misère cap `C(a - f, d - g)` with base 0:
`0` on dead labels (`f + 1 ≥ a ∨ g + 1 ≥ d`), and `Nat.choose (x + y) x - 1`
on live labels where `x = a - f - 1 ≥ 1`, `y = d - g - 1 ≥ 1`. -/
def cap (a d f g : ℕ) : ℕ :=
  if f + 1 < a ∧ g + 1 < d then
    Nat.choose ((a - f - 1) + (d - g - 1)) (a - f - 1) - 1
  else 0

theorem cap_dead {a d f g : ℕ} (h : ¬ (f + 1 < a ∧ g + 1 < d)) : cap a d f g = 0 := by
  simp [cap, h]

private theorem choose_add_ge_two {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2 ≤ Nat.choose (x + y) x := by
  obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  have h1 : (x' + 1) + (y' + 1) = (x' + y' + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ]
  have hp1 : 1 ≤ Nat.choose (x' + y' + 1) x' := Nat.choose_pos (by omega)
  have hp2 : 1 ≤ Nat.choose (x' + y' + 1) x'.succ := Nat.choose_pos (by omega)
  omega

theorem cap_pos {a d f g : ℕ} (hf : f + 1 < a) (hg : g + 1 < d) :
    1 ≤ cap a d f g := by
  simp only [cap, hf, hg, and_self, ↓reduceIte]
  have h := choose_add_ge_two (x := a - f - 1) (y := d - g - 1) (by omega) (by omega)
  omega

theorem cap_pos_iff {a d f g : ℕ} : 1 ≤ cap a d f g ↔ f + 1 < a ∧ g + 1 < d := by
  constructor
  · intro h
    by_contra hnot
    rw [cap_dead hnot] at h
    omega
  · rintro ⟨hf, hg⟩
    exact cap_pos hf hg

/-- Fundamental recurrence: for every live label `(f, g)`,
`cap a d f g = cap a d (f + 1) g + cap a d f (g + 1) + 1`. -/
theorem cap_recurrence {a d f g : ℕ} (hf : f + 1 < a) (hg : g + 1 < d) :
    cap a d f g = cap a d (f + 1) g + cap a d f (g + 1) + 1 := by
  let x := a - f - 1
  let y := d - g - 1
  have hx : 1 ≤ x := by omega
  have hy : 1 ≤ y := by omega
  have hL : cap a d f g = Nat.choose (x + y) x - 1 := by
    simp [cap, hf, hg, x, y]
  have hR1 : cap a d (f + 1) g = Nat.choose ((x - 1) + y) (x - 1) - 1 := by
    by_cases hf2 : f + 1 + 1 < a
    · simp only [cap, hf2, hg, and_self, ↓reduceIte]
      have hx1 : a - (f + 1) - 1 = x - 1 := by omega
      rw [hx1]
    · rw [cap_dead (by omega)]
      have hx1 : x - 1 = 0 := by omega
      rw [hx1, Nat.choose_zero_right]
  have hR2 : cap a d f (g + 1) = Nat.choose (x + (y - 1)) x - 1 := by
    by_cases hg2 : g + 1 + 1 < d
    · simp only [cap, hf, hg2, and_self, ↓reduceIte]
      have hy1 : d - (g + 1) - 1 = y - 1 := by omega
      rw [hy1]
    · rw [cap_dead (by omega)]
      have hy1 : y - 1 = 0 := by omega
      rw [hy1, Nat.add_zero, Nat.choose_self]
  rw [hL, hR1, hR2]
  have h1 : x + y = ((x - 1) + y) + 1 := by omega
  have h2 : x = (x - 1) + 1 := by omega
  have h3 : x + (y - 1) = (x - 1) + y := by omega
  have hp1 : 1 ≤ Nat.choose ((x - 1) + y) (x - 1) := Nat.choose_pos (by omega)
  have hp2 : 1 ≤ Nat.choose ((x - 1) + y) x := Nat.choose_pos (by omega)
  have hchoose : Nat.choose (x + y) x =
      Nat.choose ((x - 1) + y) (x - 1) + Nat.choose ((x - 1) + y) x := by
    rw [h1]
    conv_lhs => rw [h2]
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← h2]
  rw [h3, hchoose]
  omega

theorem cap_anti_left {a d f g : ℕ} : cap a d (f + 1) g ≤ cap a d f g := by
  by_cases h : f + 1 < a ∧ g + 1 < d
  · rw [cap_recurrence h.1 h.2]; omega
  · rw [cap_dead (by omega)]; exact Nat.zero_le _

theorem cap_anti_right {a d f g : ℕ} : cap a d f (g + 1) ≤ cap a d f g := by
  by_cases h : f + 1 < a ∧ g + 1 < d
  · rw [cap_recurrence h.1 h.2]; omega
  · rw [cap_dead (by omega)]; exact Nat.zero_le _

theorem cap_anti {a d f₁ g₁ f₂ g₂ : ℕ} (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    cap a d f₂ g₂ ≤ cap a d f₁ g₁ := by
  have h1 : ∀ k, cap a d (f₁ + k) g₁ ≤ cap a d f₁ g₁ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans cap_anti_left ih
  have h2 : ∀ k, cap a d f₂ (g₁ + k) ≤ cap a d f₂ g₁ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans cap_anti_right ih
  have hf_eq : f₁ + (f₂ - f₁) = f₂ := by omega
  have hg_eq : g₁ + (g₂ - g₁) = g₂ := by omega
  calc cap a d f₂ g₂ = cap a d f₂ (g₁ + (g₂ - g₁)) := by rw [hg_eq]
    _ ≤ cap a d f₂ g₁ := h2 (g₂ - g₁)
    _ = cap a d (f₁ + (f₂ - f₁)) g₁ := by rw [hf_eq]
    _ ≤ cap a d f₁ g₁ := h1 (f₂ - f₁)

/-! ### Executable Block Representation & Transition Engine -/

/-- Abstract size of a nonempty fiber on a locally finite linear order. -/
inductive BlockSize : Type
  | fin (n : ℕ)
  | lowInf
  | highInf
  | bothInf
  deriving DecidableEq, Repr

/-- A single live block `((f, g), sz)`. -/
abbrev Block := (ℕ × ℕ) × BlockSize

/-- Canonical list of live blocks, sorted strictly in `labelLt` order. -/
abbrev BlockPos := List Block

/-- Cap a `BlockSize` at cap `c`, returning `none` if empty (`fin 0`) or dead (`c = 0`). -/
def capSize (c : ℕ) : BlockSize → Option BlockSize
  | .fin 0 => none
  | .fin (n + 1) => if c == 0 then none else some (.fin (min (n + 1) c))
  | .lowInf => if c == 0 then none else some .lowInf
  | .highInf => if c == 0 then none else some .highInf
  | .bothInf => if c == 0 then none else some .bothInf

/-- Combine two nonempty `BlockSize` values under disjoint union, capped at `c`. -/
def addBlockSize (c : ℕ) : BlockSize → BlockSize → BlockSize
  | .fin n₁, .fin n₂ => .fin (min (n₁ + n₂) c)
  | .bothInf, _ => .bothInf
  | _, .bothInf => .bothInf
  | .lowInf, .highInf => .bothInf
  | .highInf, .lowInf => .bothInf
  | .lowInf, _ => .lowInf
  | _, .lowInf => .lowInf
  | .highInf, _ => .highInf
  | _, .highInf => .highInf

/-- Combine two optional `BlockSize` values at cap `c`. -/
def addOptSize (c : ℕ) : Option BlockSize → Option BlockSize → Option BlockSize
  | none, none => none
  | some s, none => capSize c s
  | none, some s => capSize c s
  | some s₁, some s₂ => capSize c (addBlockSize c s₁ s₂)

/-- Look up the block size for label `fg` in `pos`. -/
def lookupBlock : BlockPos → ℕ × ℕ → Option BlockSize
  | [], _ => none
  | (p, sz) :: rest, fg => if p == fg then some sz else lookupBlock rest fg

theorem labelLt_irrefl (p : ℕ × ℕ) : labelLt p p = false := by
  simp [labelLt]

theorem labelLt_trans {p q r : ℕ × ℕ} (h1 : labelLt p q = true) (h2 : labelLt q r = true) :
    labelLt p r = true := by
  simp only [labelLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  omega

theorem labelLt_total {p q : ℕ × ℕ} (hne : p ≠ q) :
    labelLt p q = true ∨ labelLt q p = true := by
  simp only [labelLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  by_cases h1 : p1 = q1
  · subst h1
    have h2 : p2 ≠ q2 := fun h => hne (by rw [h])
    omega
  · omega

theorem labelLt_ne {p q : ℕ × ℕ} (h : labelLt p q = true) : p ≠ q := by
  intro heq; subst heq; rw [labelLt_irrefl] at h; simp at h

/-- Strict canonical sorting invariant on keys of a `BlockPos`. -/
def SortedKeys (pos : BlockPos) : Prop :=
  (pos.map Prod.fst).Pairwise (fun p q => labelLt p q = true)

theorem SortedKeys.nodup {pos : BlockPos} (hs : SortedKeys pos) : (pos.map Prod.fst).Nodup :=
  hs.imp (fun h => labelLt_ne h)

theorem lookupBlock_eq_some_iff_mem {pos : BlockPos} (hnd : (pos.map Prod.fst).Nodup)
    {fg : ℕ × ℕ} {sz : BlockSize} :
    lookupBlock pos fg = some sz ↔ (fg, sz) ∈ pos := by
  induction pos with
  | nil => simp [lookupBlock]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [lookupBlock, List.mem_cons]
    by_cases heq : p = fg
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro h; exact Or.inl h.symm
      · rintro (h | hmem)
        · exact h.symm
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) hmem) hnd.1
    · have hbeq : (p == fg) = false := beq_false_of_ne heq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, ih hnd.2, Prod.mk.injEq]
      constructor
      · exact Or.inr
      · rintro (⟨h1, _⟩ | h2)
        · exact absurd h1.symm heq
        · exact h2

theorem lookupBlock_eq_none_iff {pos : BlockPos} {fg : ℕ × ℕ} :
    lookupBlock pos fg = none ↔ fg ∉ pos.map Prod.fst := by
  induction pos with
  | nil => simp [lookupBlock]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [lookupBlock, List.map_cons, List.mem_cons, not_or]
    by_cases heq : p = fg
    · subst heq; simp
    · have hbeq : (p == fg) = false := beq_false_of_ne heq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      exact ⟨fun h => ⟨Ne.symm heq, h⟩, fun h => h.2⟩

/-- Helper inserting a live, already-capped block `(fg, sz')` into a sorted `BlockPos`. -/
def insertBlockGo (c : ℕ) (fg : ℕ × ℕ) (sz' : BlockSize) : BlockPos → BlockPos
  | [] => [(fg, sz')]
  | (p, s) :: rest =>
    if p == fg then (p, addBlockSize c s sz') :: rest
    else if labelLt fg p then (fg, sz') :: (p, s) :: rest
    else (p, s) :: insertBlockGo c fg sz' rest

/-- Insert `(fg, sz)` into `pos`, dropping empty/dead blocks and merging equal labels. -/
def insertBlock (a d : ℕ) (fg : ℕ × ℕ) (sz : BlockSize) (pos : BlockPos) : BlockPos :=
  match capSize (cap a d fg.1 fg.2) sz with
  | none => pos
  | some sz' => insertBlockGo (cap a d fg.1 fg.2) fg sz' pos

theorem insertBlockGo_keys_mem (c : ℕ) (fg : ℕ × ℕ) (sz' : BlockSize) (pos : BlockPos)
    (x : ℕ × ℕ) :
    x ∈ (insertBlockGo c fg sz' pos).map Prod.fst ↔ x = fg ∨ x ∈ pos.map Prod.fst := by
  induction pos with
  | nil => simp [insertBlockGo]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [insertBlockGo]
    split_ifs with h1 h2
    · have hp : p = fg := eq_of_beq h1
      subst hp
      simp only [List.map_cons, List.mem_cons]
      tauto
    · simp only [List.map_cons, List.mem_cons]
    · simp only [List.map_cons, List.mem_cons, ih]
      tauto

theorem insertBlockGo_sorted (c : ℕ) (fg : ℕ × ℕ) (sz' : BlockSize) {pos : BlockPos}
    (hs : SortedKeys pos) : SortedKeys (insertBlockGo c fg sz' pos) := by
  induction pos with
  | nil => simp [SortedKeys, insertBlockGo]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [SortedKeys, List.map_cons, List.pairwise_cons] at hs
    simp only [insertBlockGo]
    split_ifs with h1 h2
    · simpa [SortedKeys, List.map_cons, List.pairwise_cons] using hs
    · simp only [SortedKeys, List.map_cons, List.pairwise_cons, List.mem_cons]
      refine ⟨fun q hq => ?_, hs.1, hs.2⟩
      rcases hq with rfl | hq
      · exact h2
      · exact labelLt_trans h2 (hs.1 q hq)
    · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
      have hlt : labelLt p fg = true := (labelLt_total hne).resolve_right (by simpa using h2)
      simp only [SortedKeys, List.map_cons, List.pairwise_cons, insertBlockGo_keys_mem]
      refine ⟨fun q hq => ?_, ih hs.2⟩
      rcases hq with rfl | hq
      · exact hlt
      · exact hs.1 q hq

theorem insertBlock_sorted (a d : ℕ) (fg : ℕ × ℕ) (sz : BlockSize) {pos : BlockPos}
    (hs : SortedKeys pos) : SortedKeys (insertBlock a d fg sz pos) := by
  unfold insertBlock
  cases capSize (cap a d fg.1 fg.2) sz with
  | none => exact hs
  | some sz' => exact insertBlockGo_sorted _ _ _ hs

theorem lookupBlock_insertBlockGo_ne (c : ℕ) (fg fg' : ℕ × ℕ) (sz' : BlockSize)
    (pos : BlockPos) (hne : fg' ≠ fg) :
    lookupBlock (insertBlockGo c fg sz' pos) fg' = lookupBlock pos fg' := by
  induction pos with
  | nil =>
    simp [insertBlockGo, lookupBlock, beq_false_of_ne (Ne.symm hne)]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [insertBlockGo]
    split_ifs with h1 h2
    · have hp : p = fg := eq_of_beq h1
      subst hp
      simp [lookupBlock, beq_false_of_ne (Ne.symm hne)]
    · simp [lookupBlock, beq_false_of_ne (Ne.symm hne)]
    · simp only [lookupBlock]
      split_ifs with h3
      · rfl
      · exact ih

theorem lookupBlock_insertBlockGo_self (c : ℕ) (fg : ℕ × ℕ) (sz' : BlockSize)
    {pos : BlockPos} (hs : SortedKeys pos) :
    lookupBlock (insertBlockGo c fg sz' pos) fg =
      match lookupBlock pos fg with
      | none => some sz'
      | some s => some (addBlockSize c s sz') := by
  induction pos with
  | nil => simp [insertBlockGo, lookupBlock]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [SortedKeys, List.map_cons, List.pairwise_cons] at hs
    simp only [insertBlockGo, lookupBlock]
    split_ifs with h1 h2
    · simp [lookupBlock, h1]
    · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
      have hnotmem : fg ∉ tl.map Prod.fst := by
        intro hmem
        have h1' := hs.1 fg hmem
        have h2' := labelLt_trans h2 h1'
        rw [labelLt_irrefl] at h2'
        simp at h2'
      have hnone : lookupBlock tl fg = none := lookupBlock_eq_none_iff.mpr hnotmem
      simp [lookupBlock, hnone]
    · simp only [lookupBlock, h1, Bool.false_eq_true, ↓reduceIte]
      exact ih hs.2

/-- All abstract splits `(below, above)` of a block of size `sz` given child caps `cL, cR`. -/
def splits (cL cR : ℕ) : BlockSize → List (BlockSize × BlockSize)
  | .bothInf => [(.lowInf, .highInf)]
  | .lowInf => (List.range (cR + 1)).map (fun k => (.lowInf, .fin k))
  | .highInf => (List.range (cL + 1)).map (fun k => (.fin k, .highInf))
  | .fin s => (List.range s).map (fun i => (.fin (min i cL), .fin (min (s - 1 - i) cR)))

/-- One-step transition on `BlockPos` when playing a card in fiber `fg` with split `(bl, ab)`. -/
def stepBlock (a d : ℕ) (pos : BlockPos) (fg : ℕ × ℕ) (bl ab : BlockSize) : BlockPos :=
  pos.foldl (fun acc entry =>
    let p := entry.1
    let s := entry.2
    if p == fg then
      insertBlock a d (fg.1 + 1, fg.2) ab (insertBlock a d (fg.1, fg.2 + 1) bl acc)
    else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
      insertBlock a d (p.1, max p.2 (fg.2 + 1)) s acc
    else
      insertBlock a d (max p.1 (fg.1 + 1), p.2) s acc) []

/-- All reachable next `BlockPos` states from `pos` in one safe move. -/
def allBlockMoves (a d : ℕ) (pos : BlockPos) : List BlockPos :=
  pos.flatMap (fun (fg, sz) =>
    (splits (cap a d fg.1 (fg.2 + 1)) (cap a d (fg.1 + 1) fg.2) sz).map
      (fun (bl, ab) => stepBlock a d pos fg bl ab))

theorem stepBlock_sorted (a d : ℕ) (pos : BlockPos) (fg : ℕ × ℕ) (bl ab : BlockSize) :
    SortedKeys (stepBlock a d pos fg bl ab) := by
  suffices ∀ (L acc : BlockPos), SortedKeys acc →
      SortedKeys (L.foldl (fun acc entry =>
        let p := entry.1
        let s := entry.2
        if p == fg then
          insertBlock a d (fg.1 + 1, fg.2) ab (insertBlock a d (fg.1, fg.2 + 1) bl acc)
        else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
          insertBlock a d (p.1, max p.2 (fg.2 + 1)) s acc
        else
          insertBlock a d (max p.1 (fg.1 + 1), p.2) s acc) acc) by
    exact this pos [] (by simp [SortedKeys])
  intro L
  induction L with
  | nil => intro acc hacc; exact hacc
  | cons hd tl ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · exact insertBlock_sorted _ _ _ _ (insertBlock_sorted _ _ _ _ hacc)
    · exact insertBlock_sorted _ _ _ _ hacc
    · exact insertBlock_sorted _ _ _ _ hacc

/-! ### Locally Finite Order Helpers for Exact Bisimulation -/

section LocallyFinite

variable {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]

theorem exists_min_of_bddBelow {S : Set α} (hne : S.Nonempty) (hbb : ∃ m, ∀ x ∈ S, m ≤ x) :
    ∃ v ∈ S, ∀ u ∈ S, v ≤ u := by
  rcases hne with ⟨x₀, hx₀⟩
  rcases hbb with ⟨m, hm⟩
  have hfin : (S ∩ Set.Icc m x₀).Finite := (Set.finite_Icc m x₀).subset Set.inter_subset_right
  have hne' : (S ∩ Set.Icc m x₀).Nonempty := ⟨x₀, hx₀, hm x₀ hx₀, le_rfl⟩
  let F := hfin.toFinset
  have hF : F.Nonempty := by
    rcases hne' with ⟨y, hy⟩
    exact ⟨y, hfin.mem_toFinset.mpr hy⟩
  refine ⟨F.min' hF, ?_, ?_⟩
  · exact (hfin.mem_toFinset.mp (Finset.min'_mem F hF)).1
  · intro u hu
    by_cases hux : u ≤ x₀
    · exact Finset.min'_le F u (hfin.mem_toFinset.mpr ⟨hu, hm u hu, hux⟩)
    · exact le_trans (hfin.mem_toFinset.mp (Finset.min'_mem F hF)).2.2 (le_of_not_ge hux)

theorem exists_max_of_bddAbove {S : Set α} (hne : S.Nonempty) (hba : ∃ M, ∀ x ∈ S, x ≤ M) :
    ∃ v ∈ S, ∀ u ∈ S, u ≤ v := by
  rcases hne with ⟨x₀, hx₀⟩
  rcases hba with ⟨M, hM⟩
  have hfin : (S ∩ Set.Icc x₀ M).Finite := (Set.finite_Icc x₀ M).subset Set.inter_subset_right
  have hne' : (S ∩ Set.Icc x₀ M).Nonempty := ⟨x₀, hx₀, le_rfl, hM x₀ hx₀⟩
  let F := hfin.toFinset
  have hF : F.Nonempty := by
    rcases hne' with ⟨y, hy⟩
    exact ⟨y, hfin.mem_toFinset.mpr hy⟩
  refine ⟨F.max' hF, ?_, ?_⟩
  · exact (hfin.mem_toFinset.mp (Finset.max'_mem F hF)).1
  · intro u hu
    by_cases hxu : x₀ ≤ u
    · exact Finset.le_max' F u (hfin.mem_toFinset.mpr ⟨hu, hxu, hM u hu⟩)
    · exact le_trans (le_of_not_ge hxu) (hfin.mem_toFinset.mp (Finset.max'_mem F hF)).2.1

theorem exists_kth_smallest_of_highInf {S : Set α}
    (hbb : ∃ m, ∀ x ∈ S, m ≤ x) (hna : ∀ B, ∃ x ∈ S, B < x) (k : ℕ) :
    ∃ v ∈ S, {u ∈ S | u < v}.Finite ∧ {u ∈ S | u < v}.ncard = k := by
  induction k with
  | zero =>
    rcases hbb with ⟨m, hm⟩
    obtain ⟨x₀, hx₀, _⟩ := hna m
    obtain ⟨v, hvS, hvmin⟩ := exists_min_of_bddBelow ⟨x₀, hx₀⟩ ⟨m, hm⟩
    have hemp : {u ∈ S | u < v} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hu; exact not_lt.mpr (hvmin u hu)
    exact ⟨v, hvS, by rw [hemp]; exact Set.finite_empty, by rw [hemp]; simp⟩
  | succ k ih =>
    rcases ih with ⟨v₀, hv₀S, hfin₀, hcard₀⟩
    let S' : Set α := {u ∈ S | v₀ < u}
    obtain ⟨x₁, hx₁S, hx₁gt⟩ := hna v₀
    obtain ⟨v, hvS', hvmin⟩ := exists_min_of_bddBelow (S := S') ⟨x₁, hx₁S, hx₁gt⟩
      ⟨v₀, fun u hu => le_of_lt hu.2⟩
    have hset : {u ∈ S | u < v} = insert v₀ {u ∈ S | u < v₀} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨huS, huv⟩
        rcases lt_trichotomy u v₀ with hlt | rfl | hgt
        · exact Or.inr ⟨huS, hlt⟩
        · exact Or.inl rfl
        · exact absurd (hvmin u ⟨huS, hgt⟩) (not_le.mpr huv)
      · rintro (rfl | ⟨huS, huv₀⟩)
        · exact ⟨hv₀S, hvS'.2⟩
        · exact ⟨huS, lt_trans huv₀ hvS'.2⟩
    have hv₀_not : v₀ ∉ {u ∈ S | u < v₀} := fun h => lt_irrefl v₀ h.2
    refine ⟨v, hvS'.1, ?_, ?_⟩
    · rw [hset]; exact hfin₀.insert v₀
    · rw [hset, Set.ncard_insert_of_notMem hv₀_not hfin₀, hcard₀]

theorem exists_kth_largest_of_lowInf {S : Set α}
    (hnb : ∀ b, ∃ x ∈ S, x < b) (hba : ∃ M, ∀ x ∈ S, x ≤ M) (k : ℕ) :
    ∃ v ∈ S, {u ∈ S | v < u}.Finite ∧ {u ∈ S | v < u}.ncard = k := by
  induction k with
  | zero =>
    rcases hba with ⟨M, hM⟩
    obtain ⟨x₀, hx₀, _⟩ := hnb M
    obtain ⟨v, hvS, hvmax⟩ := exists_max_of_bddAbove ⟨x₀, hx₀⟩ ⟨M, hM⟩
    have hemp : {u ∈ S | v < u} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hu; exact not_lt.mpr (hvmax u hu)
    exact ⟨v, hvS, by rw [hemp]; exact Set.finite_empty, by rw [hemp]; simp⟩
  | succ k ih =>
    rcases ih with ⟨v₀, hv₀S, hfin₀, hcard₀⟩
    let S' : Set α := {u ∈ S | u < v₀}
    obtain ⟨x₁, hx₁S, hx₁lt⟩ := hnb v₀
    obtain ⟨v, hvS', hvmax⟩ := exists_max_of_bddAbove (S := S') ⟨x₁, hx₁S, hx₁lt⟩
      ⟨v₀, fun u hu => le_of_lt hu.2⟩
    have hset : {u ∈ S | v < u} = insert v₀ {u ∈ S | v₀ < u} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨huS, hvu⟩
        rcases lt_trichotomy u v₀ with hlt | rfl | hgt
        · exact absurd (hvmax u ⟨huS, hlt⟩) (not_le.mpr hvu)
        · exact Or.inl rfl
        · exact Or.inr ⟨huS, hgt⟩
      · rintro (rfl | ⟨huS, hv₀u⟩)
        · exact ⟨hv₀S, hvS'.2⟩
        · exact ⟨huS, lt_trans hvS'.2 hv₀u⟩
    have hv₀_not : v₀ ∉ {u ∈ S | v₀ < u} := fun h => lt_irrefl v₀ h.2
    refine ⟨v, hvS'.1, ?_, ?_⟩
    · rw [hset]; exact hfin₀.insert v₀
    · rw [hset, Set.ncard_insert_of_notMem hv₀_not hfin₀, hcard₀]

omit [LocallyFiniteOrder α] in
theorem finite_split_card {S : Set α} (hfin : S.Finite) {v : α} (hv : v ∈ S) :
    {u ∈ S | u < v}.ncard + 1 + {u ∈ S | v < u}.ncard = S.ncard := by
  have hfin1 : {u ∈ S | u < v}.Finite := hfin.subset (fun _ h => h.1)
  have hfin2 : {u ∈ S | v < u}.Finite := hfin.subset (fun _ h => h.1)
  have hdisj : Disjoint {u ∈ S | u < v} {u ∈ S | v < u} :=
    Set.disjoint_left.mpr (fun _ h1 h2 => lt_asymm h1.2 h2.2)
  have hv_not : v ∉ {u ∈ S | u < v} ∪ {u ∈ S | v < u} := by
    rintro (h | h)
    · exact lt_irrefl v h.2
    · exact lt_irrefl v h.2
  have hunion : S = insert v ({u ∈ S | u < v} ∪ {u ∈ S | v < u}) := by
    ext u
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hu
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨hu, hlt⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hu, hgt⟩)
    · rintro (rfl | ⟨hu, _⟩ | ⟨hu, _⟩) <;> assumption
  conv_rhs => rw [hunion]
  rw [Set.ncard_insert_of_notMem hv_not (hfin1.union hfin2),
    Set.ncard_union_eq hdisj hfin1 hfin2]
  omega

omit [LocallyFiniteOrder α] in
theorem exists_ith_of_finite {S : Set α} (hfin : S.Finite) {i : ℕ} (hi : i < S.ncard) :
    ∃ v ∈ S, {u ∈ S | u < v}.ncard = i ∧ {u ∈ S | v < u}.ncard = S.ncard - 1 - i := by
  let F := hfin.toFinset
  have hFcard : F.card = S.ncard := (Set.ncard_eq_toFinset_card S hfin).symm
  let e : Fin F.card ↪o α := F.orderEmbOfFin rfl
  let idx : Fin F.card := ⟨i, by omega⟩
  let v : α := e idx
  have hvF : v ∈ F := Finset.orderEmbOfFin_mem F rfl idx
  have hvS : v ∈ S := hfin.mem_toFinset.mp hvF
  have hfilt : {u ∈ S | u < v} = (↑((Finset.univ.filter (fun j : Fin F.card => j < idx)).map
      e.toEmbedding) : Set α) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨huS, huv⟩
      have huF : u ∈ F := hfin.mem_toFinset.mpr huS
      have hrange : u ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact huF
      rcases hrange with ⟨j, rfl⟩
      exact ⟨j, e.lt_iff_lt.mp huv, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem F rfl j), e.lt_iff_lt.mpr hj⟩
  have hcard_lt : {u ∈ S | u < v}.ncard = i := by
    rw [hfilt, Set.ncard_coe_finset, Finset.card_map]
    have hbij : (Finset.univ.filter (fun j : Fin F.card => j < idx)).card = i := by
      have hsub : (Finset.univ.filter (fun j : Fin F.card => j < idx)) =
          (Finset.range i).attach.map ⟨fun x => ⟨x.1, by
            have := Finset.mem_range.mp x.2; omega⟩, fun x y h =>
              Subtype.ext (congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        constructor
        · intro hj
          exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, by ext; rfl⟩
        · rintro ⟨⟨x, hx⟩, hEq⟩
          have hx' : x = j.1 := congrArg Fin.val hEq
          change j.1 < i
          rw [← hx']
          exact Finset.mem_range.mp hx
      rw [hsub, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact hbij
  have hsum := finite_split_card hfin hvS
  exact ⟨v, hvS, hcard_lt, by omega⟩

/-! ### Exact Size-Matching Invariant and Bisimulation -/

/-- Exact correspondence between a fiber `S : Set α` (under cap `c`) and an `Option BlockSize`. -/
inductive SizeMatches (c : ℕ) (S : Set α) : Option BlockSize → Prop where
  | none (h : S = ∅) : SizeMatches c S none
  | fin (m : ℕ) (hm1 : 1 ≤ m) (hmc : m ≤ c) (hfin : S.Finite) (hcard : min S.ncard c = m) :
      SizeMatches c S (some (.fin m))
  | lowInf (hc : 1 ≤ c) (hnb : ∀ b, ∃ x ∈ S, x < b) (hba : ∃ M, ∀ x ∈ S, x ≤ M) :
      SizeMatches c S (some .lowInf)
  | highInf (hc : 1 ≤ c) (hbb : ∃ m, ∀ x ∈ S, m ≤ x) (hna : ∀ B, ∃ x ∈ S, B < x) :
      SizeMatches c S (some .highInf)
  | bothInf (hc : 1 ≤ c) (hnb : ∀ b, ∃ x ∈ S, x < b) (hna : ∀ B, ∃ x ∈ S, B < x) :
      SizeMatches c S (some .bothInf)

omit [LocallyFiniteOrder α] in
theorem SizeMatches.weaken {c c₁ : ℕ} {S : Set α} {o : Option BlockSize}
    (hc : 1 ≤ c) (hle : c ≤ c₁) (h : SizeMatches c₁ S o) :
    SizeMatches c S (o.bind (capSize c)) := by
  have hc0 : (c == 0) = false := beq_false_of_ne (by omega)
  cases h with
  | none hemp => exact SizeMatches.none hemp
  | fin m hm1 hmc hfin hcard =>
    rcases m with _ | m'
    · omega
    · simp only [Option.bind_some, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.fin (min (m' + 1) c) (by omega) (Nat.min_le_right _ _) hfin ?_
      omega
  | lowInf _ hnb hba =>
    simp only [Option.bind_some, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
    exact SizeMatches.lowInf hc hnb hba
  | highInf _ hbb hna =>
    simp only [Option.bind_some, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
    exact SizeMatches.highInf hc hbb hna
  | bothInf _ hnb hna =>
    simp only [Option.bind_some, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
    exact SizeMatches.bothInf hc hnb hna

omit [LocallyFiniteOrder α] in
theorem finite_bddAbove_of_nonempty {S : Set α} (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ M, ∀ x ∈ S, x ≤ M := by
  let F := hfin.toFinset
  have hF : F.Nonempty := by rcases hne with ⟨x, hx⟩; exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  exact ⟨F.max' hF, fun x hx => Finset.le_max' F x (hfin.mem_toFinset.mpr hx)⟩

omit [LocallyFiniteOrder α] in
theorem finite_bddBelow_of_nonempty {S : Set α} (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ m, ∀ x ∈ S, m ≤ x := by
  let F := hfin.toFinset
  have hF : F.Nonempty := by rcases hne with ⟨x, hx⟩; exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  exact ⟨F.min' hF, fun x hx => Finset.min'_le F x (hfin.mem_toFinset.mpr hx)⟩

omit [LocallyFiniteOrder α] in
theorem SizeMatches.union {c c₁ c₂ : ℕ} {S₁ S₂ : Set α} {o₁ o₂ : Option BlockSize}
    (hc : 1 ≤ c) (hle1 : c ≤ c₁) (hle2 : c ≤ c₂) (hdisj : Disjoint S₁ S₂)
    (h1 : SizeMatches c₁ S₁ o₁) (h2 : SizeMatches c₂ S₂ o₂) :
    SizeMatches c (S₁ ∪ S₂) (addOptSize c o₁ o₂) := by
  have hc0 : (c == 0) = false := beq_false_of_ne (by omega)
  cases h1 with
  | none he1 =>
    rw [he1, Set.empty_union]
    cases h2 with
    | none he2 => exact SizeMatches.none he2
    | fin m hm1 hmc hfin hcard =>
      have := (SizeMatches.fin m hm1 hmc hfin hcard).weaken hc hle2
      simpa [addOptSize] using this
    | lowInf h2c hnb hba =>
      have := (SizeMatches.lowInf h2c hnb hba).weaken hc hle2
      simpa [addOptSize] using this
    | highInf h2c hbb hna =>
      have := (SizeMatches.highInf h2c hbb hna).weaken hc hle2
      simpa [addOptSize] using this
    | bothInf h2c hnb hna =>
      have := (SizeMatches.bothInf h2c hnb hna).weaken hc hle2
      simpa [addOptSize] using this
  | fin m₁ hm1 hmc1 hfin1 hcard1 =>
    cases h2 with
    | none he2 =>
      rw [he2, Set.union_empty]
      have := (SizeMatches.fin m₁ hm1 hmc1 hfin1 hcard1).weaken hc hle1
      simpa [addOptSize] using this
    | fin m₂ hm2 hmc2 hfin2 hcard2 =>
      have hpos : 1 ≤ min (m₁ + m₂) c := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : min (m₁ + m₂) c ≠ 0)
      simp only [addOptSize, addBlockSize, hk, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      have hmin_eq : min (k + 1) c = min (m₁ + m₂) c := by omega
      refine SizeMatches.fin (min (k + 1) c) (by omega) (Nat.min_le_right _ _)
        (hfin1.union hfin2) ?_
      rw [Set.ncard_union_eq hdisj hfin1 hfin2, hmin_eq]
      omega
    | lowInf _ hnb hba =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      have hne1 : S₁.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨M₁, hM₁⟩ := finite_bddAbove_of_nonempty hfin1 hne1
      rcases hba with ⟨M₂, hM₂⟩
      refine SizeMatches.lowInf hc
        (fun b => let ⟨x, hx, hxb⟩ := hnb b; ⟨x, Or.inr hx, hxb⟩)
        ⟨max M₁ M₂, fun x hx => hx.elim (fun h => le_trans (hM₁ x h) (le_max_left _ _))
          (fun h => le_trans (hM₂ x h) (le_max_right _ _))⟩
    | highInf _ hbb hna =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      have hne1 : S₁.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨m₁', hm₁'⟩ := finite_bddBelow_of_nonempty hfin1 hne1
      rcases hbb with ⟨m₂', hm₂'⟩
      refine SizeMatches.highInf hc
        ⟨min m₁' m₂', fun x hx => hx.elim (fun h => le_trans (min_le_left _ _) (hm₁' x h))
          (fun h => le_trans (min_le_right _ _) (hm₂' x h))⟩
        (fun B => let ⟨x, hx, hxB⟩ := hna B; ⟨x, Or.inr hx, hxB⟩)
    | bothInf _ hnb hna =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      exact SizeMatches.bothInf hc
        (fun b => let ⟨x, hx, hxb⟩ := hnb b; ⟨x, Or.inr hx, hxb⟩)
        (fun B => let ⟨x, hx, hxB⟩ := hna B; ⟨x, Or.inr hx, hxB⟩)
  | lowInf _ hnb1 hba1 =>
    cases h2 with
    | none he2 =>
      rw [he2, Set.union_empty]
      simp only [addOptSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      exact SizeMatches.lowInf hc hnb1 hba1
    | fin m₂ hm2 _ hfin2 hcard2 =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      have hne2 : S₂.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨M₂, hM₂⟩ := finite_bddAbove_of_nonempty hfin2 hne2
      rcases hba1 with ⟨M₁, hM₁⟩
      refine SizeMatches.lowInf hc
        (fun b => let ⟨x, hx, hxb⟩ := hnb1 b; ⟨x, Or.inl hx, hxb⟩)
        ⟨max M₁ M₂, fun x hx => hx.elim (fun h => le_trans (hM₁ x h) (le_max_left _ _))
          (fun h => le_trans (hM₂ x h) (le_max_right _ _))⟩
    | lowInf _ _ hba2 =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      rcases hba1 with ⟨M₁, hM₁⟩; rcases hba2 with ⟨M₂, hM₂⟩
      refine SizeMatches.lowInf hc
        (fun b => let ⟨x, hx, hxb⟩ := hnb1 b; ⟨x, Or.inl hx, hxb⟩)
        ⟨max M₁ M₂, fun x hx => hx.elim (fun h => le_trans (hM₁ x h) (le_max_left _ _))
          (fun h => le_trans (hM₂ x h) (le_max_right _ _))⟩
    | highInf _ _ hna2 =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      exact SizeMatches.bothInf hc
        (fun b => let ⟨x, hx, hxb⟩ := hnb1 b; ⟨x, Or.inl hx, hxb⟩)
        (fun B => let ⟨x, hx, hxB⟩ := hna2 B; ⟨x, Or.inr hx, hxB⟩)
    | bothInf _ _ hna2 =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      exact SizeMatches.bothInf hc
        (fun b => let ⟨x, hx, hxb⟩ := hnb1 b; ⟨x, Or.inl hx, hxb⟩)
        (fun B => let ⟨x, hx, hxB⟩ := hna2 B; ⟨x, Or.inr hx, hxB⟩)
  | highInf _ hbb1 hna1 =>
    cases h2 with
    | none he2 =>
      rw [he2, Set.union_empty]
      simp only [addOptSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      exact SizeMatches.highInf hc hbb1 hna1
    | fin m₂ hm2 _ hfin2 hcard2 =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      have hne2 : S₂.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨m₂', hm₂'⟩ := finite_bddBelow_of_nonempty hfin2 hne2
      rcases hbb1 with ⟨m₁', hm₁'⟩
      refine SizeMatches.highInf hc
        ⟨min m₁' m₂', fun x hx => hx.elim (fun h => le_trans (min_le_left _ _) (hm₁' x h))
          (fun h => le_trans (min_le_right _ _) (hm₂' x h))⟩
        (fun B => let ⟨x, hx, hxB⟩ := hna1 B; ⟨x, Or.inl hx, hxB⟩)
    | lowInf _ hnb2 _ =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      exact SizeMatches.bothInf hc
        (fun b => let ⟨x, hx, hxb⟩ := hnb2 b; ⟨x, Or.inr hx, hxb⟩)
        (fun B => let ⟨x, hx, hxB⟩ := hna1 B; ⟨x, Or.inl hx, hxB⟩)
    | highInf _ hbb2 _ =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      rcases hbb1 with ⟨m₁', hm₁'⟩; rcases hbb2 with ⟨m₂', hm₂'⟩
      refine SizeMatches.highInf hc
        ⟨min m₁' m₂', fun x hx => hx.elim (fun h => le_trans (min_le_left _ _) (hm₁' x h))
          (fun h => le_trans (min_le_right _ _) (hm₂' x h))⟩
        (fun B => let ⟨x, hx, hxB⟩ := hna1 B; ⟨x, Or.inl hx, hxB⟩)
    | bothInf _ hnb2 _ =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      exact SizeMatches.bothInf hc
        (fun b => let ⟨x, hx, hxb⟩ := hnb2 b; ⟨x, Or.inr hx, hxb⟩)
        (fun B => let ⟨x, hx, hxB⟩ := hna1 B; ⟨x, Or.inl hx, hxB⟩)
  | bothInf _ hnb1 hna1 =>
    cases h2 with
    | none he2 =>
      rw [he2, Set.union_empty]
      simp only [addOptSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      exact SizeMatches.bothInf hc hnb1 hna1
    | _ =>
      simp only [addOptSize, addBlockSize, capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      exact SizeMatches.bothInf hc
        (fun b => let ⟨x, hx, hxb⟩ := hnb1 b; ⟨x, Or.inl hx, hxb⟩)
        (fun B => let ⟨x, hx, hxB⟩ := hna1 B; ⟨x, Or.inl hx, hxB⟩)

omit [LocallyFiniteOrder α] in
theorem sizeMatches_cap_fin {c : ℕ} {S : Set α} (hfin : S.Finite) (hc : 1 ≤ c) :
    SizeMatches c S (capSize c (.fin (min S.ncard c))) := by
  have hc0 : (c == 0) = false := beq_false_of_ne (by omega)
  by_cases h0 : min S.ncard c = 0
  · rw [h0]; simp only [capSize]
    exact SizeMatches.none (by
      have hcard0 : S.ncard = 0 := by omega
      exact (Set.ncard_eq_zero hfin).mp hcard0)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hk]; simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
    have hmin : min (k + 1) c = k + 1 := by omega
    rw [hmin]
    exact SizeMatches.fin (k + 1) (by omega) (by omega) hfin hk

/-- Forward split lemma, for `S` matching `sz` at cap `cL + cR + 1`: any `v ∈ S` induces a split in
`splits cL cR sz` matching `{u ∈ S | u < v}` (when `1 ≤ cL`) and `{u ∈ S | v < u}` (when `1 ≤ cR`). -/
theorem SizeMatches.split_of_mem {cL cR : ℕ} {S : Set α} {sz : BlockSize} {v : α}
    (h : SizeMatches (cL + cR + 1) S (some sz)) (hv : v ∈ S) :
    ∃ p ∈ splits cL cR sz,
      (1 ≤ cL → SizeMatches cL {u ∈ S | u < v} (capSize cL p.1)) ∧
      (1 ≤ cR → SizeMatches cR {u ∈ S | v < u} (capSize cR p.2)) := by
  cases h with
  | fin m hm1 hmc hfin hcard =>
    have hfin1 : {u ∈ S | u < v}.Finite := hfin.subset (fun _ hx => hx.1)
    have hfin2 : {u ∈ S | v < u}.Finite := hfin.subset (fun _ hx => hx.1)
    have hsum := finite_split_card hfin hv
    set i := {u ∈ S | u < v}.ncard
    set j := {u ∈ S | v < u}.ncard
    have hex : ∃ i' < m, min i' cL = min i cL ∧ min (m - 1 - i') cR = min j cR := by
      by_cases hlt : S.ncard < cL + cR + 1
      · have hm_eq : m = S.ncard := by omega
        exact ⟨i, by omega, rfl, by congr 1; omega⟩
      · have hm_eq : m = cL + cR + 1 := by omega
        by_cases hi : i < cL
        · exact ⟨i, by omega, rfl, by omega⟩
        · by_cases hj : j < cR
          · exact ⟨m - 1 - j, by omega, by omega, by omega⟩
          · exact ⟨cL, by omega, by omega, by omega⟩
    rcases hex with ⟨i', hi', h1, h2⟩
    refine ⟨(.fin (min i' cL), .fin (min (m - 1 - i') cR)), ?_, ?_, ?_⟩
    · simp only [splits, List.mem_map, List.mem_range]
      exact ⟨i', hi', rfl⟩
    · intro hcL; rw [h1]; exact sizeMatches_cap_fin hfin1 hcL
    · intro hcR; rw [h2]; exact sizeMatches_cap_fin hfin2 hcR
  | lowInf _ hnb hba =>
    rcases hba with ⟨M, hM⟩
    have hfin2 : {u ∈ S | v < u}.Finite :=
      (Set.finite_Icc v M).subset (fun u hu => ⟨le_of_lt hu.2, hM u hu.1⟩)
    set k := min {u ∈ S | v < u}.ncard cR
    refine ⟨(.lowInf, .fin k), ?_, ?_, ?_⟩
    · simp only [splits, List.mem_map, List.mem_range]
      exact ⟨k, by omega, rfl⟩
    · intro hcL
      have hc0 : (cL == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.lowInf hcL ?_ ⟨v, fun _ hu => le_of_lt hu.2⟩
      intro b
      obtain ⟨x, hxS, hxb⟩ := hnb (min b v)
      exact ⟨x, ⟨hxS, lt_of_lt_of_le hxb (min_le_right _ _)⟩, lt_of_lt_of_le hxb (min_le_left _ _)⟩
    · intro hcR; exact sizeMatches_cap_fin hfin2 hcR
  | highInf _ hbb hna =>
    rcases hbb with ⟨m, hm⟩
    have hfin1 : {u ∈ S | u < v}.Finite :=
      (Set.finite_Icc m v).subset (fun u hu => ⟨hm u hu.1, le_of_lt hu.2⟩)
    set k := min {u ∈ S | u < v}.ncard cL
    refine ⟨(.fin k, .highInf), ?_, ?_, ?_⟩
    · simp only [splits, List.mem_map, List.mem_range]
      exact ⟨k, by omega, rfl⟩
    · intro hcL; exact sizeMatches_cap_fin hfin1 hcL
    · intro hcR
      have hc0 : (cR == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.highInf hcR ⟨v, fun _ hu => le_of_lt hu.2⟩ ?_
      intro B
      obtain ⟨x, hxS, hxB⟩ := hna (max B v)
      exact ⟨x, ⟨hxS, lt_of_le_of_lt (le_max_right _ _) hxB⟩, lt_of_le_of_lt (le_max_left _ _) hxB⟩
  | bothInf _ hnb hna =>
    refine ⟨(.lowInf, .highInf), by simp [splits], ?_, ?_⟩
    · intro hcL
      have hc0 : (cL == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.lowInf hcL ?_ ⟨v, fun _ hu => le_of_lt hu.2⟩
      intro b
      obtain ⟨x, hxS, hxb⟩ := hnb (min b v)
      exact ⟨x, ⟨hxS, lt_of_lt_of_le hxb (min_le_right _ _)⟩, lt_of_lt_of_le hxb (min_le_left _ _)⟩
    · intro hcR
      have hc0 : (cR == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.highInf hcR ⟨v, fun _ hu => le_of_lt hu.2⟩ ?_
      intro B
      obtain ⟨x, hxS, hxB⟩ := hna (max B v)
      exact ⟨x, ⟨hxS, lt_of_le_of_lt (le_max_right _ _) hxB⟩, lt_of_le_of_lt (le_max_left _ _) hxB⟩

/-- Backward split lemma, for `S` matching `sz` at cap `cL + cR + 1`: every abstract split
`(bl, ab) ∈ splits cL cR sz` is realized by a concrete card `v ∈ S`. -/
theorem SizeMatches.exists_split [Nonempty α] {cL cR : ℕ} {S : Set α} {sz : BlockSize}
    {bl ab : BlockSize} (h : SizeMatches (cL + cR + 1) S (some sz))
    (hmem : (bl, ab) ∈ splits cL cR sz) :
    ∃ v ∈ S,
      (1 ≤ cL → SizeMatches cL {u ∈ S | u < v} (capSize cL bl)) ∧
      (1 ≤ cR → SizeMatches cR {u ∈ S | v < u} (capSize cR ab)) := by
  cases h with
  | fin m hm1 hmc hfin hcard =>
    simp only [splits, List.mem_map, List.mem_range, Prod.mk.injEq] at hmem
    rcases hmem with ⟨i, hi, rfl, rfl⟩
    have hex_idx : ∃ idx < S.ncard,
        min idx cL = min i cL ∧ min (S.ncard - 1 - idx) cR = min (m - 1 - i) cR := by
      by_cases hlt : S.ncard ≤ m
      · exact ⟨i, by omega, rfl, by congr 1; omega⟩
      · have hm_eq : m = cL + cR + 1 := by omega
        by_cases hil : i ≤ cL
        · exact ⟨i, by omega, rfl, by omega⟩
        · exact ⟨S.ncard - 1 - (m - 1 - i), by omega, by omega, by omega⟩
    rcases hex_idx with ⟨idx, hidx, h1, h2⟩
    obtain ⟨v, hvS, hlt_card, hgt_card⟩ := exists_ith_of_finite hfin hidx
    have hfin1 : {u ∈ S | u < v}.Finite := hfin.subset (fun _ hx => hx.1)
    have hfin2 : {u ∈ S | v < u}.Finite := hfin.subset (fun _ hx => hx.1)
    refine ⟨v, hvS, ?_, ?_⟩
    · intro hcL; rw [← h1, ← hlt_card]; exact sizeMatches_cap_fin hfin1 hcL
    · intro hcR; rw [← h2, ← hgt_card]; exact sizeMatches_cap_fin hfin2 hcR
  | lowInf _ hnb hba =>
    simp only [splits, List.mem_map, List.mem_range, Prod.mk.injEq] at hmem
    rcases hmem with ⟨k, hk, rfl, rfl⟩
    obtain ⟨v, hvS, hfin2, hcard2⟩ := exists_kth_largest_of_lowInf hnb hba k
    refine ⟨v, hvS, ?_, ?_⟩
    · intro hcL
      have hc0 : (cL == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.lowInf hcL ?_ ⟨v, fun _ hu => le_of_lt hu.2⟩
      intro b
      obtain ⟨x, hxS, hxb⟩ := hnb (min b v)
      exact ⟨x, ⟨hxS, lt_of_lt_of_le hxb (min_le_right _ _)⟩, lt_of_lt_of_le hxb (min_le_left _ _)⟩
    · intro hcR
      have hmin : min {u ∈ S | v < u}.ncard cR = k := by omega
      rw [← hmin]; exact sizeMatches_cap_fin hfin2 hcR
  | highInf _ hbb hna =>
    simp only [splits, List.mem_map, List.mem_range, Prod.mk.injEq] at hmem
    rcases hmem with ⟨k, hk, rfl, rfl⟩
    obtain ⟨v, hvS, hfin1, hcard1⟩ := exists_kth_smallest_of_highInf hbb hna k
    refine ⟨v, hvS, ?_, ?_⟩
    · intro hcL
      have hmin : min {u ∈ S | u < v}.ncard cL = k := by omega
      rw [← hmin]; exact sizeMatches_cap_fin hfin1 hcL
    · intro hcR
      have hc0 : (cR == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.highInf hcR ⟨v, fun _ hu => le_of_lt hu.2⟩ ?_
      intro B
      obtain ⟨x, hxS, hxB⟩ := hna (max B v)
      exact ⟨x, ⟨hxS, lt_of_le_of_lt (le_max_right _ _) hxB⟩, lt_of_le_of_lt (le_max_left _ _) hxB⟩
  | bothInf _ hnb hna =>
    simp only [splits, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    obtain ⟨v₀⟩ := ‹Nonempty α›
    obtain ⟨v, hvS, _⟩ := hna v₀
    refine ⟨v, hvS, ?_, ?_⟩
    · intro hcL
      have hc0 : (cL == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.lowInf hcL ?_ ⟨v, fun _ hu => le_of_lt hu.2⟩
      intro b
      obtain ⟨x, hxS, hxb⟩ := hnb (min b v)
      exact ⟨x, ⟨hxS, lt_of_lt_of_le hxb (min_le_right _ _)⟩, lt_of_lt_of_le hxb (min_le_left _ _)⟩
    · intro hcR
      have hc0 : (cR == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.highInf hcR ⟨v, fun _ hu => le_of_lt hu.2⟩ ?_
      intro B
      obtain ⟨x, hxS, hxB⟩ := hna (max B v)
      exact ⟨x, ⟨hxS, lt_of_le_of_lt (le_max_right _ _) hxB⟩, lt_of_le_of_lt (le_max_left _ _) hxB⟩

/-- Full relational invariant: `pos` is sorted, all its keys are live, and for every live
`(f, g)`, `Fiber r f g` matches `lookupBlock pos (f, g)` at cap `cap a d f g`. -/
def Matches (a d : ℕ) (r : List α) (pos : BlockPos) : Prop :=
  SortedKeys pos ∧
  (∀ b ∈ pos, b.1.1 + 1 < a ∧ b.1.2 + 1 < d) ∧
  (∀ f g, f + 1 < a → g + 1 < d →
    SizeMatches (cap a d f g) (Fiber r f g) (lookupBlock pos (f, g)))

private def contrib (r : List α) (v : α) (fg fg' : ℕ × ℕ) (p : ℕ × ℕ) : Set α :=
  if p = fg then
    (if (fg.1, fg.2 + 1) = fg' then {u ∈ Fiber r fg.1 fg.2 | u < v} else ∅) ∪
    (if (fg.1 + 1, fg.2) = fg' then {u ∈ Fiber r fg.1 fg.2 | v < u} else ∅)
  else if p.1 ≤ fg.1 ∧ fg.2 ≤ p.2 then
    if (p.1, max p.2 (fg.2 + 1)) = fg' then Fiber r p.1 p.2 else ∅
  else
    if (max p.1 (fg.1 + 1), p.2) = fg' then Fiber r p.1 p.2 else ∅

omit [LocallyFiniteOrder α] in
private theorem contrib_subset_fiber (r : List α) (v : α) (fg fg' p : ℕ × ℕ) :
    contrib r v fg fg' p ⊆ Fiber r p.1 p.2 := by
  unfold contrib
  by_cases h1 : p = fg
  · subst h1
    simp only [↓reduceIte]
    intro u hu
    rcases hu with h | h
    · split_ifs at h; exact h.1; exact h.elim
    · split_ifs at h; exact h.1; exact h.elim
  · simp only [h1, ↓reduceIte]
    split_ifs <;> [exact Set.Subset.rfl; exact Set.empty_subset _; exact Set.Subset.rfl; exact Set.empty_subset _]

omit [LocallyFiniteOrder α] in
private theorem fiber_disjoint_of_ne {r : List α} {p q : ℕ × ℕ} (hne : p ≠ q) :
    Disjoint (Fiber r p.1 p.2) (Fiber r q.1 q.2) := by
  refine Set.disjoint_left.mpr (fun u hp hq => hne ?_)
  exact Prod.ext (hp.2.1.symm.trans hq.2.1) (hp.2.2.symm.trans hq.2.2)

omit [LocallyFiniteOrder α] in
private theorem sizeMatches_insertBlock {a d : ℕ} {fg fg' : ℕ × ℕ} {sz : BlockSize}
    {acc : BlockPos} {S_acc S_new : Set α} {c_new : ℕ}
    (hs : SortedKeys acc) (hfg'_live : fg'.1 + 1 < a ∧ fg'.2 + 1 < d)
    (hacc : SizeMatches (cap a d fg'.1 fg'.2) S_acc (lookupBlock acc fg'))
    (hnew : fg = fg' →
      cap a d fg'.1 fg'.2 ≤ c_new ∧ Disjoint S_acc S_new ∧
      SizeMatches c_new S_new (capSize c_new sz)) :
    SizeMatches (cap a d fg'.1 fg'.2)
      (S_acc ∪ if fg = fg' then S_new else ∅)
      (lookupBlock (insertBlock a d fg sz acc) fg') := by
  have hc_pos : 1 ≤ cap a d fg'.1 fg'.2 := cap_pos hfg'_live.1 hfg'_live.2
  by_cases heq : fg = fg'
  · subst heq
    simp only [↓reduceIte]
    rcases hnew rfl with ⟨hle, hdisj, hSnew⟩
    have hSnew_cap : SizeMatches (cap a d fg.1 fg.2) S_new (capSize (cap a d fg.1 fg.2) sz) := by
      have hw := hSnew.weaken hc_pos hle
      have hbind : (capSize c_new sz).bind (capSize (cap a d fg.1 fg.2)) =
          capSize (cap a d fg.1 fg.2) sz := by
        have hc0 : (cap a d fg.1 fg.2 == 0) = false := beq_false_of_ne (by omega)
        have hc1 : (c_new == 0) = false := beq_false_of_ne (by omega)
        cases sz with
        | fin n =>
          cases n with
          | zero => simp [capSize]
          | succ n =>
            simp only [capSize, hc1, hc0, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
            rcases hk : min (n + 1) c_new with _ | k
            · omega
            · simp only [Option.some.injEq, BlockSize.fin.injEq]
              omega
        | lowInf => simp [capSize, hc1, hc0]
        | highInf => simp [capSize, hc1, hc0]
        | bothInf => simp [capSize, hc1, hc0]
      rwa [hbind] at hw
    unfold insertBlock
    cases hcap : capSize (cap a d fg.1 fg.2) sz with
    | none =>
      rw [hcap] at hSnew_cap
      cases hSnew_cap with
      | none hemp => rw [hemp, Set.union_empty]; exact hacc
    | some sz' =>
      rw [lookupBlock_insertBlockGo_self _ _ _ hs]
      rw [hcap] at hSnew_cap
      have hun := SizeMatches.union hc_pos le_rfl le_rfl hdisj hacc hSnew_cap
      cases hlook : lookupBlock acc fg with
      | none =>
        rw [hlook] at hun
        have hcap_idem : capSize (cap a d fg.1 fg.2) sz' = some sz' := by
          have hc0 : (cap a d fg.1 fg.2 == 0) = false := beq_false_of_ne (by omega)
          cases sz with
          | fin n =>
            cases n with
            | zero => simp [capSize] at hcap
            | succ n =>
              simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcap
              subst hcap
              have hpos : 1 ≤ min (n + 1) (cap a d fg.1 fg.2) := by omega
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
                (by omega : min (n + 1) (cap a d fg.1 fg.2) ≠ 0)
              rw [hk]; simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                BlockSize.fin.injEq]; omega
          | lowInf => simp [capSize, hc0] at hcap; subst hcap; simp [capSize, hc0]
          | highInf => simp [capSize, hc0] at hcap; subst hcap; simp [capSize, hc0]
          | bothInf => simp [capSize, hc0] at hcap; subst hcap; simp [capSize, hc0]
        simpa [addOptSize, hcap_idem] using hun
      | some s =>
        rw [hlook] at hun
        have hcap_add : capSize (cap a d fg.1 fg.2) (addBlockSize (cap a d fg.1 fg.2) s sz') =
            some (addBlockSize (cap a d fg.1 fg.2) s sz') := by
          have hc0 : (cap a d fg.1 fg.2 == 0) = false := beq_false_of_ne (by omega)
          rw [hlook] at hacc
          cases hacc <;> cases hSnew_cap <;> simp [addBlockSize, capSize, hc0]
          rename_i m₁ hm1 _ _ _ m₂ hm2 _ _ _
          rcases hk : min (m₁ + m₂) (cap a d fg.1 fg.2) with _ | k
          · omega
          · simp only [Option.some.injEq, BlockSize.fin.injEq]
            omega
        simpa [addOptSize, hcap_add] using hun
  · simp only [heq, ↓reduceIte, Set.union_empty]
    unfold insertBlock
    cases capSize (cap a d fg.1 fg.2) sz with
    | none => exact hacc
    | some sz' =>
      rw [lookupBlock_insertBlockGo_ne _ _ _ _ _ (Ne.symm heq)]
      exact hacc

omit [LocallyFiniteOrder α] in
/-- Core transition theorem: playing `v ∈ Fiber r fg.1 fg.2` whose split is `(bl, ab)`
preserves `Matches` under `stepBlock a d pos fg bl ab`. -/
theorem matches_stepBlock {a d : ℕ} {r : List α} {pos : BlockPos} {fg : ℕ × ℕ} {v : α}
    {bl ab : BlockSize}
    (hm : Matches a d r pos) (hv : v ∈ Fiber r fg.1 fg.2)
    (hbl : 1 ≤ cap a d fg.1 (fg.2 + 1) →
      SizeMatches (cap a d fg.1 (fg.2 + 1)) {u ∈ Fiber r fg.1 fg.2 | u < v}
        (capSize (cap a d fg.1 (fg.2 + 1)) bl))
    (hab : 1 ≤ cap a d (fg.1 + 1) fg.2 →
      SizeMatches (cap a d (fg.1 + 1) fg.2) {u ∈ Fiber r fg.1 fg.2 | v < u}
        (capSize (cap a d (fg.1 + 1) fg.2) ab)) :
    Matches a d (r ++ [v]) (stepBlock a d pos fg bl ab) := by
  refine ⟨stepBlock_sorted a d pos fg bl ab, ?_, ?_⟩
  · -- All inserted keys are live (because `insertBlock` drops entries with `cap = 0`)
    suffices ∀ (L acc : BlockPos),
        (∀ b ∈ acc, b.1.1 + 1 < a ∧ b.1.2 + 1 < d) →
        ∀ b ∈ L.foldl (fun acc entry =>
          let p := entry.1; let s := entry.2
          if p == fg then
            insertBlock a d (fg.1 + 1, fg.2) ab (insertBlock a d (fg.1, fg.2 + 1) bl acc)
          else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
            insertBlock a d (p.1, max p.2 (fg.2 + 1)) s acc
          else
            insertBlock a d (max p.1 (fg.1 + 1), p.2) s acc) acc,
        b.1.1 + 1 < a ∧ b.1.2 + 1 < d by
      exact this pos [] (by simp)
    have hins_live : ∀ (q : ℕ × ℕ) (sz : BlockSize) (acc : BlockPos),
        (∀ b ∈ acc, b.1.1 + 1 < a ∧ b.1.2 + 1 < d) →
        ∀ b ∈ insertBlock a d q sz acc, b.1.1 + 1 < a ∧ b.1.2 + 1 < d := by
      intro q sz acc hacc b hb
      unfold insertBlock at hb
      cases hcap : capSize (cap a d q.1 q.2) sz with
      | none => rw [hcap] at hb; exact hacc b hb
      | some sz' =>
        rw [hcap] at hb
        have hq_live : q.1 + 1 < a ∧ q.2 + 1 < d := by
          apply cap_pos_iff.mp
          by_contra h0
          have hc0 : cap a d q.1 q.2 = 0 := by omega
          rw [hc0] at hcap
          cases sz with
          | fin n => cases n <;> simp [capSize] at hcap
          | lowInf => simp [capSize] at hcap
          | highInf => simp [capSize] at hcap
          | bothInf => simp [capSize] at hcap
        have hmem_key : b.1 ∈ (insertBlockGo (cap a d q.1 q.2) q sz' acc).map Prod.fst :=
          List.mem_map_of_mem hb
        rw [insertBlockGo_keys_mem] at hmem_key
        rcases hmem_key with heq | hmem_old
        · rw [heq]; exact hq_live
        · rw [List.mem_map] at hmem_old
          rcases hmem_old with ⟨b', hb', hfst⟩
          rw [← hfst]; exact hacc b' hb'
    intro L
    induction L with
    | nil => intro acc hacc; exact hacc
    | cons hd tl ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact hins_live _ _ _ (hins_live _ _ _ hacc)
      · exact hins_live _ _ _ hacc
      · exact hins_live _ _ _ hacc
  · -- Exact `SizeMatches` for every live `(f', g')`
    intro f' g' hf' hg'
    let fg' : ℕ × ℕ := (f', g')
    -- Fold invariant: `acc` matches `S_acc`, disjoint from remaining `L`
    have hfold : ∀ (L acc : BlockPos) (S_acc : Set α),
        SortedKeys acc →
        (L.map Prod.fst).Nodup →
        (∀ b ∈ L, b ∈ pos) →
        SizeMatches (cap a d f' g') S_acc (lookupBlock acc fg') →
        (∀ b ∈ L, Disjoint S_acc (Fiber r b.1.1 b.1.2)) →
        SizeMatches (cap a d f' g')
          (S_acc ∪ ⋃ b ∈ L, contrib r v fg fg' b.1)
          (lookupBlock (L.foldl (fun acc entry =>
            let p := entry.1; let s := entry.2
            if p == fg then
              insertBlock a d (fg.1 + 1, fg.2) ab (insertBlock a d (fg.1, fg.2 + 1) bl acc)
            else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
              insertBlock a d (p.1, max p.2 (fg.2 + 1)) s acc
            else
              insertBlock a d (max p.1 (fg.1 + 1), p.2) s acc) acc) fg') := by
      intro L
      induction L with
      | nil =>
        intro acc S_acc _ _ _ hacc _
        simpa using hacc
      | cons hd tl ih =>
        intro acc S_acc hs_acc hnd_L hsub_L hacc hdisj_L
        rcases hd with ⟨p, s⟩
        simp only [List.map_cons, List.nodup_cons] at hnd_L
        have hp_mem : (p, s) ∈ pos := hsub_L (p, s) List.mem_cons_self
        have hp_live : p.1 + 1 < a ∧ p.2 + 1 < d := hm.2.1 (p, s) hp_mem
        have hp_look : lookupBlock pos p = some s :=
          (lookupBlock_eq_some_iff_mem hm.1.nodup).mpr hp_mem
        have hp_sm : SizeMatches (cap a d p.1 p.2) (Fiber r p.1 p.2) (some s) := by
          rw [← hp_look]; exact hm.2.2 p.1 p.2 hp_live.1 hp_live.2
        have hcap_s_eq : capSize (cap a d p.1 p.2) s = some s := by
          have hc_pos_p : 1 ≤ cap a d p.1 p.2 := cap_pos hp_live.1 hp_live.2
          have hc0 : (cap a d p.1 p.2 == 0) = false := beq_false_of_ne (by omega)
          cases hp_sm with
          | fin m hm1 hmc _ _ =>
            rcases m with _ | k
            · omega
            · simp [capSize, hc0, Nat.min_eq_left hmc]
          | lowInf => simp [capSize, hc0]
          | highInf => simp [capSize, hc0]
          | bothInf => simp [capSize, hc0]
        have hdisj_hd : Disjoint S_acc (Fiber r p.1 p.2) := hdisj_L (p, s) List.mem_cons_self
        have hdisj_tl : ∀ b ∈ tl, Disjoint (S_acc ∪ contrib r v fg fg' p) (Fiber r b.1.1 b.1.2) := by
          intro b hb
          refine Set.disjoint_union_left.mpr ⟨hdisj_L b (List.mem_cons_of_mem _ hb), ?_⟩
          have hne : p ≠ b.1 := fun heq => hnd_L.1 (heq ▸ List.mem_map_of_mem hb)
          exact (fiber_disjoint_of_ne hne).mono_left (contrib_subset_fiber r v fg fg' p)
        have hunion_eq : S_acc ∪ ⋃ b ∈ (p, s) :: tl, contrib r v fg fg' b.1 =
            (S_acc ∪ contrib r v fg fg' p) ∪ ⋃ b ∈ tl, contrib r v fg fg' b.1 := by
          ext u; simp [Set.mem_iUnion, or_assoc]
        rw [hunion_eq]
        simp only [List.foldl_cons]
        split_ifs with h1 h2
        · have hp : p = fg := eq_of_beq h1
          rw [hp] at hdisj_hd hdisj_tl ⊢
          have hs1 : SortedKeys (insertBlock a d (fg.1, fg.2 + 1) bl acc) :=
            insertBlock_sorted _ _ _ _ hs_acc
          have hs2 : SortedKeys (insertBlock a d (fg.1 + 1, fg.2) ab
              (insertBlock a d (fg.1, fg.2 + 1) bl acc)) :=
            insertBlock_sorted _ _ _ _ hs1
          have hstep1 := sizeMatches_insertBlock (a := a) (d := d)
            (fg := (fg.1, fg.2 + 1)) (fg' := fg') (sz := bl)
            (S_new := {u ∈ Fiber r fg.1 fg.2 | u < v}) (c_new := cap a d fg.1 (fg.2 + 1))
            hs_acc ⟨hf', hg'⟩ hacc (fun heq => by
              have hcl : 1 ≤ cap a d fg.1 (fg.2 + 1) := by
                rcases Prod.mk.inj heq with ⟨r1, r2⟩
                rw [r1, r2]; exact cap_pos hf' hg'
              refine ⟨by rw [← heq], hdisj_hd.mono_right (fun _ h => h.1), hbl hcl⟩)
          have hdisj1 : Disjoint (S_acc ∪ if (fg.1, fg.2 + 1) = fg' then
              {u ∈ Fiber r fg.1 fg.2 | u < v} else ∅) {u ∈ Fiber r fg.1 fg.2 | v < u} := by
            refine Set.disjoint_union_left.mpr ⟨hdisj_hd.mono_right (fun _ h => h.1), ?_⟩
            split_ifs
            · exact Set.disjoint_left.mpr (fun _ h1' h2' => lt_asymm h1'.2 h2'.2)
            · exact Set.disjoint_left.mpr (fun _ h => h.elim)
          have hstep2 := sizeMatches_insertBlock (a := a) (d := d)
            (fg := (fg.1 + 1, fg.2)) (fg' := fg') (sz := ab)
            (S_new := {u ∈ Fiber r fg.1 fg.2 | v < u}) (c_new := cap a d (fg.1 + 1) fg.2)
            hs1 ⟨hf', hg'⟩ hstep1 (fun heq => by
              have hcr : 1 ≤ cap a d (fg.1 + 1) fg.2 := by
                rcases Prod.mk.inj heq with ⟨r1, r2⟩
                rw [r1, r2]; exact cap_pos hf' hg'
              refine ⟨by rw [← heq], hdisj1, hab hcr⟩)
          have hset_eq : (S_acc ∪ if (fg.1, fg.2 + 1) = fg' then
                {u ∈ Fiber r fg.1 fg.2 | u < v} else ∅) ∪
              (if (fg.1 + 1, fg.2) = fg' then {u ∈ Fiber r fg.1 fg.2 | v < u} else ∅) =
              S_acc ∪ contrib r v fg fg' fg := by
            simp [contrib, Set.union_assoc]
          rw [hset_eq] at hstep2
          exact ih _ _ hs2 hnd_L.2 (fun b hb => hsub_L b (List.mem_cons_of_mem _ hb)) hstep2 hdisj_tl
        · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          have hstep := sizeMatches_insertBlock (a := a) (d := d)
            (fg := (p.1, max p.2 (fg.2 + 1))) (fg' := fg') (sz := s)
            (S_new := Fiber r p.1 p.2) (c_new := cap a d p.1 p.2)
            hs_acc ⟨hf', hg'⟩ hacc (fun heq => by
              rcases Prod.mk.inj heq with ⟨r1, r2⟩
              dsimp only [fg'] at r1 r2 ⊢
              refine ⟨?_, hdisj_hd, by rw [hcap_s_eq]; exact hp_sm⟩
              rw [← r1, ← r2]
              exact cap_anti le_rfl (le_max_left _ _))
          have hset_eq : S_acc ∪ (if (p.1, max p.2 (fg.2 + 1)) = fg' then Fiber r p.1 p.2 else ∅) =
              S_acc ∪ contrib r v fg fg' p := by
            simp [contrib, hne, h2.1, h2.2]
          rw [hset_eq] at hstep
          exact ih _ _ (insertBlock_sorted _ _ _ _ hs_acc) hnd_L.2
            (fun b hb => hsub_L b (List.mem_cons_of_mem _ hb)) hstep hdisj_tl
        · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h2
          have hnot : ¬ (p.1 ≤ fg.1 ∧ fg.2 ≤ p.2) := fun ⟨a1, a2⟩ => h2 a1 a2
          have hstep := sizeMatches_insertBlock (a := a) (d := d)
            (fg := (max p.1 (fg.1 + 1), p.2)) (fg' := fg') (sz := s)
            (S_new := Fiber r p.1 p.2) (c_new := cap a d p.1 p.2)
            hs_acc ⟨hf', hg'⟩ hacc (fun heq => by
              rcases Prod.mk.inj heq with ⟨r1, r2⟩
              dsimp only [fg'] at r1 r2 ⊢
              refine ⟨?_, hdisj_hd, by rw [hcap_s_eq]; exact hp_sm⟩
              rw [← r1, ← r2]
              exact cap_anti (le_max_left _ _) le_rfl)
          have hset_eq : S_acc ∪ (if (max p.1 (fg.1 + 1), p.2) = fg' then Fiber r p.1 p.2 else ∅) =
              S_acc ∪ contrib r v fg fg' p := by
            simp [contrib, hne, hnot]
          rw [hset_eq] at hstep
          exact ih _ _ (insertBlock_sorted _ _ _ _ hs_acc) hnd_L.2
            (fun b hb => hsub_L b (List.mem_cons_of_mem _ hb)) hstep hdisj_tl
    have hmain := hfold pos [] ∅ (by simp [SortedKeys]) hm.1.nodup (fun _ h => h)
      (SizeMatches.none rfl) (fun _ _ => Set.disjoint_left.mpr (fun _ h => h.elim))
    -- Finally, identify `∅ ∪ ⋃ b ∈ pos, contrib r v fg fg' b.1 = Fiber (r ++ [v]) f' g'`
    have hfiber_eq : (∅ ∪ ⋃ b ∈ pos, contrib r v fg fg' b.1) = Fiber (r ++ [v]) f' g' := by
      rw [Set.empty_union]
      ext u
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨p, s⟩, hp_mem, hu⟩
        have hu_fib : u ∈ Fiber r p.1 p.2 := contrib_subset_fiber r v fg fg' p hu
        unfold contrib at hu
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
              · simp only [incEnd_append_singleton, hright.2, ↓reduceIte, hright.1.2.1, hv.2.1,
                  ← r1]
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
                  subst heq'; exact h1 (Prod.ext (hu.2.1.symm.trans hv.2.1) (hu.2.2.symm.trans hv.2.2)))
                exact h2 ((fiber_lt_iff hu hv h1).mp huv)
              refine ⟨?_, ?_, ?_⟩
              · simp only [List.mem_append, List.mem_singleton, not_or]
                exact ⟨hu.1, ne_of_gt hvu⟩
              · simp only [incEnd_append_singleton, hvu, ↓reduceIte, hu.2.1, hv.2.1, r1]
              · simp only [decEnd_append_singleton, not_lt.mpr (le_of_lt hvu), ↓reduceIte,
                  hu.2.2, r2]
            · exact hu.elim
      · rintro ⟨hu_not, hinc', hdec'⟩
        have hu_r : u ∉ r := fun h => hu_not (List.mem_append_left [v] h)
        have huv_ne : u ≠ v := fun h => hu_not (List.mem_append_right r (by simp [h]))
        let f₂ := incEnd r u
        let g₂ := decEnd r u
        have hu_fib : u ∈ Fiber r f₂ g₂ := ⟨hu_r, rfl, rfl⟩
        rw [incEnd_append_singleton, hv.2.1] at hinc'
        rw [decEnd_append_singleton, hv.2.2] at hdec'
        have hf₂_lt : f₂ + 1 < a := by
          split_ifs at hinc'
          · have : f₂ ≤ max f₂ (fg.1 + 1) := le_max_left _ _; omega
          · omega
        have hg₂_lt : g₂ + 1 < d := by
          split_ifs at hdec'
          · have : g₂ ≤ max g₂ (fg.2 + 1) := le_max_left _ _; omega
          · omega
        have hlook_ne : lookupBlock pos (f₂, g₂) ≠ none := by
          intro hnone
          have hsm := hm.2.2 f₂ g₂ hf₂_lt hg₂_lt
          rw [hnone] at hsm
          cases hsm with
          | none hemp => rw [hemp] at hu_fib; exact hu_fib
        obtain ⟨s, hs_eq⟩ := Option.ne_none_iff_exists'.mp hlook_ne
        have hp_mem : ((f₂, g₂), s) ∈ pos := (lookupBlock_eq_some_iff_mem hm.1.nodup).mp hs_eq
        refine ⟨((f₂, g₂), s), hp_mem, ?_⟩
        unfold contrib
        rcases lt_or_gt_of_ne huv_ne with huv | hvu
        · simp only [not_lt.mpr (le_of_lt huv), ↓reduceIte] at hinc'
          simp only [huv, ↓reduceIte] at hdec'
          by_cases h1 : (f₂, g₂) = fg
          · simp only [h1, ↓reduceIte]; left
            rcases Prod.mk.inj h1 with ⟨rf, rg⟩
            have hfg'_eq : (fg.1, fg.2 + 1) = fg' := by
              apply Prod.ext
              · change fg.1 = f'; omega
              · change fg.2 + 1 = g'; change max g₂ (fg.2 + 1) = g' at hdec'; omega
            simp only [hfg'_eq, ↓reduceIte]
            exact ⟨by rw [← rf, ← rg]; exact hu_fib, huv⟩
          · simp only [h1, ↓reduceIte]
            have hord := (fiber_lt_iff hu_fib hv h1).mp huv
            simp only [hord, and_self, ↓reduceIte]
            have hfg'_eq : (f₂, max g₂ (fg.2 + 1)) = fg' := Prod.ext hinc' hdec'
            simp only [hfg'_eq, ↓reduceIte]; exact hu_fib
        · simp only [hvu, ↓reduceIte] at hinc'
          simp only [not_lt.mpr (le_of_lt hvu), ↓reduceIte] at hdec'
          by_cases h1 : (f₂, g₂) = fg
          · simp only [h1, ↓reduceIte]; right
            rcases Prod.mk.inj h1 with ⟨rf, rg⟩
            have hfg'_eq : (fg.1 + 1, fg.2) = fg' := by
              apply Prod.ext
              · change fg.1 + 1 = f'; change max f₂ (fg.1 + 1) = f' at hinc'; omega
              · change fg.2 = g'; omega
            simp only [hfg'_eq, ↓reduceIte]
            exact ⟨by rw [← rf, ← rg]; exact hu_fib, hvu⟩
          · simp only [h1, ↓reduceIte]
            have hord := (fiber_lt_iff hv hu_fib (Ne.symm h1)).mp hvu
            have hnot : ¬ (f₂ ≤ fg.1 ∧ fg.2 ≤ g₂) := fun ⟨a1, a2⟩ =>
              h1 (Prod.ext (le_antisymm a1 hord.1) (le_antisymm hord.2 a2))
            simp only [hnot, ↓reduceIte]
            have hfg'_eq : (max f₂ (fg.1 + 1), g₂) = fg' := Prod.ext hinc' hdec'
            simp only [hfg'_eq, ↓reduceIte]; exact hu_fib
    rwa [hfiber_eq] at hmain

/-- Forward bisimulation from a nonterminal row `r` matching `pos`: every safe concrete move
`v ∉ r` (`r ++ [v]` nonterminal) leads to a matching position in `allBlockMoves a d pos`. -/
theorem matches_append_forward {a d : ℕ} {r : List α} {pos : BlockPos} {v : α}
    (hm : Matches a d r pos) (hnt : ¬ IsTerminal a d r) (hv : v ∉ r)
    (hnt' : ¬ IsTerminal a d (r ++ [v])) :
    ∃ pos' ∈ allBlockMoves a d pos, Matches a d (r ++ [v]) pos' := by
  have hlive : incEnd r v + 1 < a ∧ decEnd r v + 1 < d := by
    rw [isTerminal_append_singleton_iff hnt v] at hnt'; omega
  let fg : ℕ × ℕ := (incEnd r v, decEnd r v)
  have hv_fib : v ∈ Fiber r fg.1 fg.2 := ⟨hv, rfl, rfl⟩
  have hlook_ne : lookupBlock pos fg ≠ none := by
    intro hnone
    have hsm := hm.2.2 fg.1 fg.2 hlive.1 hlive.2
    rw [hnone] at hsm
    cases hsm with | none hemp => rw [hemp] at hv_fib; exact hv_fib
  obtain ⟨sz, hsz⟩ := Option.ne_none_iff_exists'.mp hlook_ne
  have hmem_pos : (fg, sz) ∈ pos := (lookupBlock_eq_some_iff_mem hm.1.nodup).mp hsz
  have hsm : SizeMatches (cap a d fg.1 fg.2) (Fiber r fg.1 fg.2) (some sz) := by
    rw [← hsz]; exact hm.2.2 fg.1 fg.2 hlive.1 hlive.2
  have hrec : cap a d fg.1 fg.2 = cap a d fg.1 (fg.2 + 1) + cap a d (fg.1 + 1) fg.2 + 1 := by
    dsimp only [fg]
    rw [cap_recurrence hlive.1 hlive.2]; omega
  rw [hrec] at hsm
  obtain ⟨⟨bl, ab⟩, hsp, hbl, hab⟩ := hsm.split_of_mem hv_fib
  refine ⟨stepBlock a d pos fg bl ab, ?_, matches_stepBlock hm hv_fib hbl hab⟩
  simp only [allBlockMoves, List.mem_flatMap, List.mem_map]
  exact ⟨(fg, sz), hmem_pos, (bl, ab), hsp, rfl⟩

/-- Backward bisimulation from a nonterminal row `r` matching `pos`: every admissible split
`(bl, ab)` of a block present in `pos` at label `fg` is realized by a safe concrete card `v ∉ r`. -/
theorem matches_append_backward [Nonempty α] {a d : ℕ} {r : List α} {pos : BlockPos}
    {fg : ℕ × ℕ} {sz bl ab : BlockSize}
    (hm : Matches a d r pos) (hnt : ¬ IsTerminal a d r)
    (hlook : lookupBlock pos fg = some sz)
    (hsp : (bl, ab) ∈ splits (cap a d fg.1 (fg.2 + 1)) (cap a d (fg.1 + 1) fg.2) sz) :
    ∃ v : α, v ∉ r ∧ ¬ IsTerminal a d (r ++ [v]) ∧
      Matches a d (r ++ [v]) (stepBlock a d pos fg bl ab) := by
  have hmem_pos : (fg, sz) ∈ pos := (lookupBlock_eq_some_iff_mem hm.1.nodup).mp hlook
  have hlive : fg.1 + 1 < a ∧ fg.2 + 1 < d := hm.2.1 (fg, sz) hmem_pos
  have hsm : SizeMatches (cap a d fg.1 fg.2) (Fiber r fg.1 fg.2) (some sz) := by
    rw [← hlook]; exact hm.2.2 fg.1 fg.2 hlive.1 hlive.2
  have hrec : cap a d fg.1 fg.2 = cap a d fg.1 (fg.2 + 1) + cap a d (fg.1 + 1) fg.2 + 1 := by
    rw [cap_recurrence hlive.1 hlive.2]; omega
  rw [hrec] at hsm
  obtain ⟨v, hv_fib, hbl, hab⟩ := hsm.exists_split hsp
  have hnt' : ¬ IsTerminal a d (r ++ [v]) := by
    rw [isTerminal_append_singleton_iff hnt v, hv_fib.2.1, hv_fib.2.2]
    omega
  exact ⟨v, hv_fib.1, hnt', matches_stepBlock hm hv_fib hbl hab⟩

/-! ### Verified Block Strategy DAG Certificate (Balanced `BinTree` Storage) -/

/-- Balanced binary tree map keyed by `Nat` bit-addressing, giving `O(log N)`
pure-kernel lookup and `O(log N)` recursion depth. -/
inductive BinTree (α : Type*) : Type _
  | empty
  | node (val : α) (left right : BinTree α)

/-- Bit-indexed lookup: `0` selects the root; `2 * k + 1` descends left with `k`;
`2 * k + 2` descends right with `k`. -/
def BinTree.get? {α : Type*} : BinTree α → Nat → Option α
  | .empty, _ => none
  | .node val left right, idx =>
    match idx with
    | 0 => some val
    | n + 1 =>
      if n % 2 == 0 then left.get? (n / 2)
      else right.get? (n / 2)

/-- Structural universal check over all entries in a `BinTree`. -/
def BinTree.all {α : Type*} (p : α → Bool) : BinTree α → Bool
  | .empty => true
  | .node val left right => p val && left.all p && right.all p

omit [LinearOrder α] [LocallyFiniteOrder α] in
theorem BinTree.all_get? {β : Type*} {p : β → Bool} {t : BinTree β}
    (hall : t.all p = true) : ∀ {idx : Nat} {v : β}, t.get? idx = some v → p v = true := by
  induction t with
  | empty => intro idx v h; simp [BinTree.get?] at h
  | node val left right ihl ihr =>
    simp only [BinTree.all, Bool.and_eq_true] at hall
    intro idx v h
    cases idx with
    | zero =>
      simp only [BinTree.get?, Option.some.injEq] at h
      subst h; exact hall.1.1
    | succ n =>
      simp only [BinTree.get?] at h
      split_ifs at h
      · exact ihl hall.1.2 h
      · exact ihr hall.2 h

/-- A winning-strategy DAG certificate on `BlockPos`.
- `pNodes`: P-positions paired with N-node indices matching `allBlockMoves a d pos` 1-to-1.
- `nNodes`: N-positions paired with winning move `(fg, bl, ab)` and target P-node index. -/
structure BlockCert where
  pNodes : BinTree (BlockPos × List Nat)
  nNodes : BinTree (BlockPos × (ℕ × ℕ) × BlockSize × BlockSize × Nat)

def checkBlockPEdges
    (nNodes : BinTree (BlockPos × (ℕ × ℕ) × BlockSize × BlockSize × Nat)) :
    List BlockPos → List Nat → Bool
  | [], [] => true
  | q :: qs, idx :: idxs =>
    match nNodes.get? idx with
    | some (npos, _, _, _, _) => (q == npos) && checkBlockPEdges nNodes qs idxs
    | none => false
  | _, _ => false

def checkBlockCert (a d : ℕ) (cert : BlockCert) : Bool :=
  cert.pNodes.all (fun (pos, idxs) =>
    checkBlockPEdges cert.nNodes (allBlockMoves a d pos) idxs) &&
  cert.nNodes.all (fun (pos, fg, bl, ab, targetP) =>
    match lookupBlock pos fg with
    | none => false
    | some sz =>
      (splits (cap a d fg.1 (fg.2 + 1)) (cap a d (fg.1 + 1) fg.2) sz).contains (bl, ab) &&
      match cert.pNodes.get? targetP with
      | some (ppos, _) => stepBlock a d pos fg bl ab == ppos
      | none => false)

omit [LinearOrder α] [LocallyFiniteOrder α] in
private theorem checkBlockPEdges_spec
    {nNodes : BinTree (BlockPos × (ℕ × ℕ) × BlockSize × BlockSize × Nat)}
    {qs : List BlockPos} {idxs : List Nat}
    (h : checkBlockPEdges nNodes qs idxs = true) {q : BlockPos} (hmem : q ∈ qs) :
    ∃ (idx : Nat) (m : (ℕ × ℕ) × BlockSize × BlockSize × Nat),
      nNodes.get? idx = some (q, m) := by
  induction qs generalizing idxs with
  | nil => simp at hmem
  | cons q₀ qs' ih =>
    cases idxs with
    | nil => simp [checkBlockPEdges] at h
    | cons i is =>
      simp only [checkBlockPEdges] at h
      cases hget : nNodes.get? i with
      | none => simp [hget] at h
      | some entry =>
        rcases entry with ⟨npos, fg, bl, ab, tp⟩
        simp only [hget, Bool.and_eq_true, beq_iff_eq] at h
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact ⟨i, (fg, bl, ab, tp), by rw [hget, h.1]⟩
        · exact ih h.2 hmem

/-- Pure-kernel soundness of a verified `BlockCert` (`1 ≤ a`, `1 ≤ d`, non-terminal `Nodup` rows)
on any nonempty locally finite linear order (covering both `ℤ` and `ℕ`), proved by Erdős–Szekeres
strong induction. -/
theorem blockCert_sound [Nonempty α] {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {cert : BlockCert}
    (hcert : checkBlockCert a d cert = true) :
    ∀ n : ℕ, ∀ r : List α, r.Nodup → ¬ IsTerminal a d r →
      (a - 1) * (d - 1) + 1 - r.length ≤ n →
      (∀ (i : Nat) (p : BlockPos) (e : List Nat),
        cert.pNodes.get? i = some (p, e) → Matches a d r p → MisereLoss a d r) ∧
      (∀ (j : Nat) (q : BlockPos) (fg : ℕ × ℕ) (bl ab : BlockSize) (t : Nat),
        cert.nNodes.get? j = some (q, fg, bl, ab, t) →
        Matches a d r q → MisereWin a d r) := by
  simp only [checkBlockCert, Bool.and_eq_true] at hcert
  rcases hcert with ⟨hp_all, hn_all⟩
  intro n
  induction n with
  | zero =>
    intro r hnodup hnt hlen
    exact absurd (erdos_szekeres_run ha hd hnodup (by omega)) hnt
  | succ n ih =>
    intro r hnodup hnt hlen
    have hstep_ih : ∀ v : α, v ∉ r → ¬ IsTerminal a d (r ++ [v]) →
        (∀ (i : Nat) (p : BlockPos) (e : List Nat), cert.pNodes.get? i = some (p, e) →
          Matches a d (r ++ [v]) p → MisereLoss a d (r ++ [v])) ∧
        (∀ (j : Nat) (q : BlockPos) (fg : ℕ × ℕ) (bl ab : BlockSize) (t : Nat),
          cert.nNodes.get? j = some (q, fg, bl, ab, t) →
          Matches a d (r ++ [v]) q → MisereWin a d (r ++ [v])) := by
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
      have hp_ok := BinTree.all_get? hp_all hget
      refine MisereLoss.mk (fun v hv hnt' => ?_)
      obtain ⟨pos', hpos'_mem, hm'⟩ := matches_append_forward hm hnt hv hnt'
      obtain ⟨j, ⟨fg, bl, ab, t⟩, hj⟩ := checkBlockPEdges_spec hp_ok hpos'_mem
      exact (hstep_ih v hv hnt').2 j pos' fg bl ab t hj hm'
    · intro j q fg bl ab t hget hm
      have hn_ok := BinTree.all_get? hn_all hget
      cases hlook : lookupBlock q fg with
      | none => simp [hlook] at hn_ok
      | some sz =>
        simp only [hlook, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hn_ok
        rcases hn_ok with ⟨hsp, ht_match⟩
        cases hgetp : cert.pNodes.get? t with
        | none => simp [hgetp] at ht_match
        | some pentry =>
          rcases pentry with ⟨ppos, pe⟩
          simp only [hgetp, beq_iff_eq] at ht_match
          obtain ⟨v, hv, hnt', hm'⟩ := matches_append_backward hm hnt hlook hsp
          rw [ht_match] at hm'
          exact MisereWin.mk v hv hnt' ((hstep_ih v hv hnt').1 t ppos pe hgetp hm')

end LocallyFinite

/-! ### Initial Empty-Row Realizations on `ℤ` and `ℕ` -/

theorem matches_nil_int {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) :
    Matches a d ([] : List ℤ) [((0, 0), .bothInf)] := by
  refine ⟨by simp [SortedKeys], fun b hb => by
    simp only [List.mem_singleton] at hb; subst hb; dsimp only; omega, ?_⟩
  intro f g hf hg
  by_cases h0 : f = 0 ∧ g = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp only [lookupBlock, beq_self_eq_true, ↓reduceIte]
    refine SizeMatches.bothInf (cap_pos hf hg) ?_ ?_
    · intro b; exact ⟨b - 1, ⟨by simp, incEnd_nil _, decEnd_nil _⟩, by omega⟩
    · intro B; exact ⟨B + 1, ⟨by simp, incEnd_nil _, decEnd_nil _⟩, by omega⟩
  · have hne : (0, 0) ≠ (f, g) := fun h => h0 (by rcases Prod.mk.inj h with ⟨r1, r2⟩; exact ⟨r1.symm, r2.symm⟩)
    simp only [lookupBlock, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    refine SizeMatches.none ?_
    ext x
    simp only [Fiber, Set.mem_ofPred_eq, incEnd_nil, decEnd_nil, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h1, h2⟩
    exact h0 ⟨h1.symm, h2.symm⟩

theorem matches_nil_nat {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) :
    Matches a d ([] : List ℕ) [((0, 0), .highInf)] := by
  refine ⟨by simp [SortedKeys], fun b hb => by
    simp only [List.mem_singleton] at hb; subst hb; dsimp only; omega, ?_⟩
  intro f g hf hg
  by_cases h0 : f = 0 ∧ g = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp only [lookupBlock, beq_self_eq_true, ↓reduceIte]
    refine SizeMatches.highInf (cap_pos hf hg) ⟨0, fun x _ => Nat.zero_le x⟩ ?_
    intro B; exact ⟨B + 1, ⟨by simp, incEnd_nil _, decEnd_nil _⟩, by omega⟩
  · have hne : (0, 0) ≠ (f, g) := fun h => h0 (by rcases Prod.mk.inj h with ⟨r1, r2⟩; exact ⟨r1.symm, r2.symm⟩)
    simp only [lookupBlock, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    refine SizeMatches.none ?_
    ext x
    simp only [Fiber, Set.mem_ofPred_eq, incEnd_nil, decEnd_nil, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h1, h2⟩
    exact h0 ⟨h1.symm, h2.symm⟩

end RunGameZ
