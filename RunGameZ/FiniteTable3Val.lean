/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.NormalBase1
public import RunGameZ.MaxLeanKernel
public import RunGameZ.SharpFinKernel

import Mathlib.Tactic

/-!
# Three-Valued Finite-Deck Misère Play and Exact Base-1 (`cap1` + `hasDead`) Certificate Kernel

Formalizes exact 3-valued misère play (`Misere3Win`, `Misere3Loss`, `Misere3Draw`) on
arbitrary finite linear orders `α` (in particular `Fin n` for `1 ≤ n ≤ 20`, including
decks strictly below the Erdős–Szekeres bound `(a - 1) * (d - 1) + 1` where deck exhaustion
produces a draw rather than a vacuous loss).

Key components:
- `Misere3Win`, `Misere3Loss`, `Misere3Draw`: 3-valued finite-deck misère predicates
  (treating deck exhaustion as a draw; proved equivalent to `MisereWin` / `MisereLoss` in
  `misere3_iff_misere_of_card_ge` for positive run lengths `1 ≤ a`, `1 ≤ d` on any finite
  linear order with `(a - 1) * (d - 1) + 1 ≤ Fintype.card α` and every duplicate-free
  nonterminal row `r`, i.e., `r.Nodup` and `¬ IsTerminal a d r`).
- `Fin3State := Bool × SFPos`: pairs a `hasDead : Bool` bit (whether any unused terminal
  card exists) with the base-1 capped live-fiber list (`1 ≤ s ≤ cap1 a d f g`).
- `Matches3`: exact relational bisimulation invariant on finite linear orders, proved
  closed under both forward and backward safe transitions (`matches3_forward`,
  `matches3_backward`) for `a ≤ 9` and `d ≤ 5` (matching the domain of `cap1Fast`).
- Pure-kernel `BinTree` certificate checkers `checkPTreeFin3` (proving `Misere3Loss` and
  `Misere3Win` via `pOnlyFin3_loss` and `pOnlyFin3_win`) and `checkNonWTreeFin3` (proving
  `¬ Misere3Win`, `¬ Misere3Loss`, and hence `Misere3Draw` via `nonWFin3_not_win` and
  `nonWFin3_draw`), parameterized by the `O(1)` lookup table `cap1Fast` and proved sound
  for `a ≤ 9` and `d ≤ 5`.
-/

@[expose] public section

namespace RunGameZ

/-! ### 1. Three-Valued Finite-Deck Misère Predicates -/

universe u

mutual
  /-- Three-valued misère win for the player to move from row `r`: there exists a safe
  unused card `v` such that the opponent loses from `r ++ [v]`. -/
  inductive Misere3Win {α : Type u} [LinearOrder α] (a d : ℕ) : List α → Prop
    | mk {r : List α} (v : α) (hv : v ∉ r) (hnt : ¬ IsTerminal a d (r ++ [v]))
        (hloss : Misere3Loss a d (r ++ [v])) : Misere3Win a d r

  /-- Three-valued misère loss for the player to move from row `r`: at least one unused
  card remains (ruling out deck exhaustion), and every safe unused card leads to a win
  for the opponent. -/
  inductive Misere3Loss {α : Type u} [LinearOrder α] (a d : ℕ) : List α → Prop
    | mk {r : List α} (hne : ∃ v : α, v ∉ r)
        (hwin : ∀ v : α, v ∉ r → ¬ IsTerminal a d (r ++ [v]) →
          Misere3Win a d (r ++ [v])) : Misere3Loss a d r
end

/-- Three-valued misère Draw: neither player has a forced win. -/
def Misere3Draw {α : Type*} [LinearOrder α] (a d : ℕ) (r : List α) : Prop :=
  ¬ Misere3Win a d r ∧ ¬ Misere3Loss a d r

/-- For positive run lengths (`1 ≤ a`, `1 ≤ d`) on a finite linear order with
`(a - 1) * (d - 1) + 1 ≤ Fintype.card α`, deck exhaustion cannot occur from any duplicate-free
nonterminal row `r` (`r.Nodup` and `¬ IsTerminal a d r`), so `Misere3Win`/`Misere3Loss`
agree with `MisereWin`/`MisereLoss` at `r`. -/
theorem misere3_iff_misere_of_card_ge {α : Type*} [LinearOrder α] [Fintype α]
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hcard : (a - 1) * (d - 1) + 1 ≤ Fintype.card α)
    {r : List α} (hnd : r.Nodup) (hnt : ¬ IsTerminal a d r) :
    (Misere3Win a d r ↔ MisereWin a d r) ∧ (Misere3Loss a d r ↔ MisereLoss a d r) := by
  suffices ∀ k : ℕ, ∀ r : List α, r.Nodup → ¬ IsTerminal a d r →
      (a - 1) * (d - 1) + 1 - r.length ≤ k →
      (Misere3Win a d r ↔ MisereWin a d r) ∧ (Misere3Loss a d r ↔ MisereLoss a d r) by
    exact this ((a - 1) * (d - 1) + 1 - r.length) r hnd hnt le_rfl
  intro k
  induction k with
  | zero =>
    intro r hnd hnt hlen
    exact absurd (erdos_szekeres_run ha hd hnd (by omega)) hnt
  | succ k ih =>
    intro r hnd hnt hlen
    have hstep : ∀ v : α, v ∉ r → ¬ IsTerminal a d (r ++ [v]) →
        (Misere3Win a d (r ++ [v]) ↔ MisereWin a d (r ++ [v])) ∧
        (Misere3Loss a d (r ++ [v]) ↔ MisereLoss a d (r ++ [v])) := by
      intro v hv hnt'
      have hnd' : (r ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton v, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
      have hlen' : (r ++ [v]).length ≤ (a - 1) * (d - 1) := by
        by_contra hgt
        exact hnt' (erdos_szekeres_run ha hd hnd' (by omega))
      exact ih (r ++ [v]) hnd' hnt' (by simp only [List.length_append, List.length_singleton] at hlen' ⊢; omega)
    have hne : ∃ v : α, v ∉ r := by
      have hrlen : r.length ≤ (a - 1) * (d - 1) := by
        by_contra hgt
        exact hnt (erdos_szekeres_run ha hd hnd (by omega))
      exact exists_notMem_of_length_lt_card (by omega)
    constructor
    · constructor
      · rintro ⟨v, hv, hnt', hloss⟩
        exact MisereWin.mk v hv hnt' ((hstep v hv hnt').2.mp hloss)
      · rintro ⟨v, hv, hnt', hloss⟩
        exact Misere3Win.mk v hv hnt' ((hstep v hv hnt').2.mpr hloss)
    · constructor
      · rintro ⟨_, hwin⟩
        exact MisereLoss.mk (fun v hv hnt' => (hstep v hv hnt').1.mp (hwin v hv hnt'))
      · rintro ⟨hwin⟩
        exact Misere3Loss.mk hne (fun v hv hnt' => (hstep v hv hnt').1.mpr (hwin v hv hnt'))

/-! ### 2. `O(1)` Base-1 Cap Function (`cap1Fast`) for `a ≤ 9, d ≤ 5` -/

/-- Precomputed `2 * Nat.choose (x + y) x - 1` for `1 ≤ x ≤ 8, 1 ≤ y ≤ 4`. -/
def cap1Delta : ℕ → ℕ → ℕ
  | 1, 1 => 3   | 1, 2 => 5   | 1, 3 => 7    | 1, 4 => 9
  | 2, 1 => 5   | 2, 2 => 11  | 2, 3 => 19   | 2, 4 => 29
  | 3, 1 => 7   | 3, 2 => 19  | 3, 3 => 39   | 3, 4 => 69
  | 4, 1 => 9   | 4, 2 => 29  | 4, 3 => 69   | 4, 4 => 139
  | 5, 1 => 11  | 5, 2 => 41  | 5, 3 => 111  | 5, 4 => 251
  | 6, 1 => 13  | 6, 2 => 55  | 6, 3 => 167  | 6, 4 => 419
  | 7, 1 => 15  | 7, 2 => 71  | 7, 3 => 239  | 7, 4 => 659
  | 8, 1 => 17  | 8, 2 => 89  | 8, 3 => 329  | 8, 4 => 989
  | _, _ => 1

/-- Fast `O(1)` base-1 cap matching `cap1 a d f g` for all `a ≤ 9, d ≤ 5`. -/
def cap1Fast (a d f g : ℕ) : ℕ :=
  if f + 1 < a ∧ g + 1 < d then cap1Delta (a - f - 1) (d - g - 1) else 1

private theorem cap1Delta_eq {x y : ℕ} (hx1 : 1 ≤ x) (hx8 : x ≤ 8) (hy1 : 1 ≤ y) (hy4 : y ≤ 4) :
    cap1Delta x y = 2 * Nat.choose (x + y) x - 1 := by
  interval_cases x <;> interval_cases y <;> rfl

theorem cap1Fast_eq {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5) (f g : ℕ) :
    cap1Fast a d f g = cap1 a d f g := by
  by_cases h : f + 1 < a ∧ g + 1 < d
  · simp only [cap1Fast, cap1, h, and_self, ↓reduceIte]
    exact cap1Delta_eq (by omega) (by omega) (by omega) (by omega)
  · simp [cap1Fast, cap1, h]

/-! ### 3. Executable 3-Valued State & Transition Engine (`Fin3State`) -/

/-- Three-valued finite-deck abstract state: `(hasDead, liveBlocks)` where
`hasDead = true` iff at least one unused dead (terminal) card exists, and
`liveBlocks : SFPos` holds live blocks `((f, g), s)` with `1 ≤ s ≤ cap1 a d f g`. -/
abbrev Fin3State := Bool × SFPos

/-- Insert a live, already-capped `(fg, sz)` (`1 ≤ sz ≤ c`) into a sorted `SFPos`. -/
def insertFin3Go (c : ℕ) (fg : ℕ × ℕ) (sz : ℕ) : SFPos → SFPos
  | [] => [(fg, sz)]
  | (p, s) :: rest =>
    if p == fg then (p, min (s + sz) c) :: rest
    else if labelLt fg p then (fg, sz) :: (p, s) :: rest
    else (p, s) :: insertFin3Go c fg sz rest

/-- Insert `(fg, sz)` into `st`: if `sz = 0` do nothing; if `fg` is live insert capped
at `cap1Fast a d fg.1 fg.2`; if `fg` is dead set `hasDead = true`. -/
def insertFin3 (a d : ℕ) (fg : ℕ × ℕ) (sz : ℕ) (st : Fin3State) : Fin3State :=
  if sz == 0 then st
  else if fg.1 + 1 < a && fg.2 + 1 < d then
    let c := cap1Fast a d fg.1 fg.2
    (st.1, insertFin3Go c fg (min sz c) st.2)
  else
    (true, st.2)

/-- One-step transition on `Fin3State` when playing a live card in fiber `fg` with split `(bl, ab)`. -/
def stepFin3 (a d : ℕ) (st : Fin3State) (fg : ℕ × ℕ) (bl ab : ℕ) : Fin3State :=
  st.2.foldl (fun acc entry =>
    let p := entry.1
    let s := entry.2
    if p == fg then
      insertFin3 a d (fg.1 + 1, fg.2) ab (insertFin3 a d (fg.1, fg.2 + 1) bl acc)
    else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
      insertFin3 a d (p.1, max p.2 (fg.2 + 1)) s acc
    else
      insertFin3 a d (max p.1 (fg.1 + 1), p.2) s acc) (st.1, [])

/-- All legal finite splits `(bl, ab)` of a live block of capped size `s`. -/
def splitsFin3 (cL cR s : ℕ) : List (ℕ × ℕ) :=
  (List.range s).map (fun i => (min i cL, min (s - 1 - i) cR))

/-- `O(1)` arithmetic split test matching `splitsFin3` using kernel-primitive `Nat.ble`/`==`. -/
def isValidSplitFin3 (cL cR s bl ab : ℕ) : Bool :=
  Nat.ble bl cL && Nat.ble ab cR && Nat.ble (bl + ab + 1) s &&
    (bl == cL || ab == cR || bl + ab + 1 == s)

theorem isValidSplitFin3_sound {cL cR s bl ab : ℕ}
    (h : isValidSplitFin3 cL cR s bl ab = true) :
    (bl, ab) ∈ splitsFin3 cL cR s := by
  simp only [isValidSplitFin3, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hbL, haR⟩, hsum⟩, hcase⟩
  simp only [splitsFin3, List.mem_map, List.mem_range, Prod.mk.injEq]
  by_cases hlt : bl < cL
  · refine ⟨bl, by omega, by omega, ?_⟩
    rcases hcase with (rfl | rfl) | heq <;> omega
  · refine ⟨s - 1 - ab, by omega, by omega, by omega⟩

/-- All reachable next `Fin3State`s from `st` in one safe move. -/
def allMovesFin3 (a d : ℕ) (st : Fin3State) : List Fin3State :=
  st.2.flatMap (fun (fg, s) =>
    (splitsFin3 (cap1Fast a d fg.1 (fg.2 + 1)) (cap1Fast a d (fg.1 + 1) fg.2) s).map
      (fun (bl, ab) => stepFin3 a d st fg bl ab))

private theorem mem_allMovesFin3 {a d : ℕ} {st : Fin3State} {fg : ℕ × ℕ} {s bl ab : ℕ}
    (hmem : (fg, s) ∈ st.2)
    (hsp : (bl, ab) ∈ splitsFin3 (cap1Fast a d fg.1 (fg.2 + 1)) (cap1Fast a d (fg.1 + 1) fg.2) s) :
    stepFin3 a d st fg bl ab ∈ allMovesFin3 a d st := by
  unfold allMovesFin3
  rw [List.mem_flatMap]
  refine ⟨(fg, s), hmem, ?_⟩
  rw [List.mem_map]
  exact ⟨(bl, ab), hsp, rfl⟩

private theorem insertFin3Go_keys_mem (c : ℕ) (fg : ℕ × ℕ) (sz : ℕ) (pos : SFPos) (x : ℕ × ℕ) :
    x ∈ (insertFin3Go c fg sz pos).map Prod.fst ↔ x = fg ∨ x ∈ pos.map Prod.fst := by
  induction pos with
  | nil => simp [insertFin3Go]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [insertFin3Go]
    split_ifs with h1 h2
    · have hp : p = fg := eq_of_beq h1
      subst hp; simp only [List.map_cons, List.mem_cons]; tauto
    · simp only [List.map_cons, List.mem_cons]
    · simp only [List.map_cons, List.mem_cons, ih]; tauto

private theorem insertFin3Go_sorted (c : ℕ) (fg : ℕ × ℕ) (sz : ℕ) {pos : SFPos}
    (hs : SortedSF pos) : SortedSF (insertFin3Go c fg sz pos) := by
  induction pos with
  | nil => simp [SortedSF, insertFin3Go]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [SortedSF, List.map_cons, List.pairwise_cons] at hs
    simp only [insertFin3Go]
    split_ifs with h1 h2
    · simpa [SortedSF, List.map_cons, List.pairwise_cons] using hs
    · simp only [SortedSF, List.map_cons, List.pairwise_cons, List.mem_cons]
      refine ⟨fun q hq => ?_, hs.1, hs.2⟩
      rcases hq with rfl | hq
      · exact h2
      · exact labelLt_trans h2 (hs.1 q hq)
    · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
      have hlt : labelLt p fg = true := (labelLt_total hne).resolve_right (by simpa using h2)
      simp only [SortedSF, List.map_cons, List.pairwise_cons, insertFin3Go_keys_mem]
      refine ⟨fun q hq => ?_, ih hs.2⟩
      rcases hq with rfl | hq
      · exact hlt
      · exact hs.1 q hq

private theorem insertFin3_sorted (a d : ℕ) (fg : ℕ × ℕ) (sz : ℕ) {st : Fin3State}
    (hs : SortedSF st.2) : SortedSF (insertFin3 a d fg sz st).2 := by
  unfold insertFin3
  split_ifs
  · exact hs
  · exact insertFin3Go_sorted _ _ _ hs
  · exact hs

private theorem insertFin3Go_bounds {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5)
    {fg : ℕ × ℕ} (hlive : fg.1 + 1 < a ∧ fg.2 + 1 < d)
    {sz : ℕ} (hsz1 : 1 ≤ sz) (hsz2 : sz ≤ cap1 a d fg.1 fg.2)
    {pos : SFPos}
    (hb : ∀ b ∈ pos, b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2) :
    ∀ b ∈ insertFin3Go (cap1Fast a d fg.1 fg.2) fg sz pos,
      b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2 := by
  rw [cap1Fast_eq ha hd]
  induction pos with
  | nil =>
    intro b hbm
    simp only [insertFin3Go, List.mem_singleton] at hbm
    subst hbm; exact ⟨hlive.1, hlive.2, hsz1, hsz2⟩
  | cons hdtl tl ih =>
    rcases hdtl with ⟨p, s⟩
    have hbp := hb (p, s) List.mem_cons_self
    have hbtl : ∀ b ∈ tl, b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2 :=
      fun b hbm => hb b (List.mem_cons_of_mem _ hbm)
    intro b hbm
    simp only [insertFin3Go] at hbm
    split_ifs at hbm with h1 h2
    · have hp : p = fg := eq_of_beq h1
      subst hp
      simp only [List.mem_cons] at hbm
      rcases hbm with rfl | htl
      · dsimp only at hbp ⊢; exact ⟨hlive.1, hlive.2, by omega, Nat.min_le_right _ _⟩
      · exact hbtl b htl
    · simp only [List.mem_cons] at hbm
      rcases hbm with rfl | rfl | htl
      · exact ⟨hlive.1, hlive.2, hsz1, hsz2⟩
      · exact hbp
      · exact hbtl b htl
    · simp only [List.mem_cons] at hbm
      rcases hbm with rfl | htl
      · exact hbp
      · exact ih hbtl b htl

private theorem insertFin3_bounds {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5)
    (fg : ℕ × ℕ) (sz : ℕ) {st : Fin3State}
    (hb : ∀ b ∈ st.2, b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2) :
    ∀ b ∈ (insertFin3 a d fg sz st).2,
      b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2 := by
  unfold insertFin3
  split_ifs with h0 hlive
  · exact hb
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlive
    have hsz1 : 1 ≤ sz := by
      have : sz ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      omega
    have hc1 : 1 ≤ cap1 a d fg.1 fg.2 := cap1_pos a d fg.1 fg.2
    have hce : cap1Fast a d fg.1 fg.2 = cap1 a d fg.1 fg.2 := cap1Fast_eq ha hd fg.1 fg.2
    exact insertFin3Go_bounds ha hd hlive (by rw [hce]; omega) (by rw [hce]; exact Nat.min_le_right _ _) hb
  · exact hb

private theorem lookupSF_insertFin3Go_ne (c : ℕ) (fg fg' : ℕ × ℕ) (sz : ℕ)
    (pos : SFPos) (hne : fg' ≠ fg) :
    lookupSF (insertFin3Go c fg sz pos) fg' = lookupSF pos fg' := by
  induction pos with
  | nil => simp [insertFin3Go, lookupSF, beq_false_of_ne (Ne.symm hne)]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [insertFin3Go]
    split_ifs with h1 h2
    · have hp : p = fg := eq_of_beq h1
      subst hp; simp [lookupSF, beq_false_of_ne (Ne.symm hne)]
    · simp [lookupSF, beq_false_of_ne (Ne.symm hne)]
    · simp only [lookupSF]
      split_ifs with h3
      · rfl
      · exact ih

private theorem lookupSF_insertFin3Go_self (c : ℕ) (fg : ℕ × ℕ) (sz : ℕ) (hsz : sz ≤ c)
    {pos : SFPos} (hs : SortedSF pos) :
    lookupSF (insertFin3Go c fg sz pos) fg = min (lookupSF pos fg + sz) c := by
  induction pos with
  | nil => simp [insertFin3Go, lookupSF, Nat.min_eq_left hsz]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [SortedSF, List.map_cons, List.pairwise_cons] at hs
    simp only [insertFin3Go]
    split_ifs with h1 h2
    · have hp : p = fg := eq_of_beq h1
      subst hp; simp [lookupSF]
    · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
      have hnotmem : fg ∉ tl.map Prod.fst := by
        intro hmem
        have hlt := labelLt_trans h2 (hs.1 fg hmem)
        rw [labelLt_irrefl] at hlt; simp at hlt
      have h0 : lookupSF tl fg = 0 := lookupSF_eq_zero_of_notMem hnotmem
      simp [lookupSF, beq_false_of_ne hne, h0, Nat.min_eq_left hsz]
    · simp only [lookupSF, h1, Bool.false_eq_true, ↓reduceIte]
      exact ih hs.2

private theorem lookupSF_le_cap1 {a d : ℕ} {pos : SFPos}
    (hb : ∀ b ∈ pos, b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2)
    (fg : ℕ × ℕ) : lookupSF pos fg ≤ cap1 a d fg.1 fg.2 := by
  induction pos with
  | nil => simp [lookupSF]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [lookupSF]
    split_ifs with h
    · have hp : p = fg := eq_of_beq h
      subst hp
      exact (hb (p, s) List.mem_cons_self).2.2.2
    · exact ih (fun b hbm => hb b (List.mem_cons_of_mem _ hbm))

private theorem lookupSF_insertFin3' {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5)
    (fg fg' : ℕ × ℕ) (sz : ℕ) {st : Fin3State} (hs : SortedSF st.2)
    (hb : ∀ b ∈ st.2, b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2)
    (hlive' : fg'.1 + 1 < a ∧ fg'.2 + 1 < d) :
    lookupSF (insertFin3 a d fg sz st).2 fg' =
      if fg = fg' then min (lookupSF st.2 fg' + sz) (cap1 a d fg'.1 fg'.2)
      else lookupSF st.2 fg' := by
  unfold insertFin3
  by_cases h0 : sz = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    split_ifs with heq
    · have hle := lookupSF_le_cap1 hb fg'
      simp [Nat.min_eq_left hle]
    · rfl
  · have hbeq : (sz == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hlive : fg.1 + 1 < a ∧ fg.2 + 1 < d
    · simp only [hlive.1, hlive.2, decide_true, Bool.and_self, ↓reduceIte]
      by_cases heq : fg = fg'
      · subst heq
        rw [cap1Fast_eq ha hd, lookupSF_insertFin3Go_self _ _ _ (Nat.min_le_right _ _) hs]
        simp only [↓reduceIte]
        omega
      · rw [lookupSF_insertFin3Go_ne _ _ _ _ _ (Ne.symm heq)]
        simp [heq]
    · have hnot : (decide (fg.1 + 1 < a) && decide (fg.2 + 1 < d)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        exact not_and_or.mp hlive
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : fg = fg'
      · subst heq; exact absurd hlive' hlive
      · simp [heq]

private theorem fst_insertFin3 (a d : ℕ) (fg : ℕ × ℕ) (sz : ℕ) (st : Fin3State) :
    (insertFin3 a d fg sz st).1 =
      (st.1 || (decide (0 < sz) && !(decide (fg.1 + 1 < a) && decide (fg.2 + 1 < d)))) := by
  unfold insertFin3
  by_cases h0 : sz = 0
  · subst h0; simp
  · have hbeq : (sz == 0) = false := beq_false_of_ne h0
    have hpos : 0 < sz := by omega
    by_cases hlive : fg.1 + 1 < a ∧ fg.2 + 1 < d
    · simp [hbeq, hpos, hlive.1, hlive.2]
    · have hnot : (decide (fg.1 + 1 < a) && decide (fg.2 + 1 < d)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        exact not_and_or.mp hlive
      simp [hbeq, hpos, hnot]

private theorem stepFin3_sorted (a d : ℕ) (st : Fin3State) (fg : ℕ × ℕ) (bl ab : ℕ) :
    SortedSF (stepFin3 a d st fg bl ab).2 := by
  suffices ∀ (L : SFPos) (acc : Fin3State), SortedSF acc.2 →
      SortedSF (L.foldl (fun acc entry =>
        let p := entry.1; let s := entry.2
        if p == fg then
          insertFin3 a d (fg.1 + 1, fg.2) ab (insertFin3 a d (fg.1, fg.2 + 1) bl acc)
        else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
          insertFin3 a d (p.1, max p.2 (fg.2 + 1)) s acc
        else
          insertFin3 a d (max p.1 (fg.1 + 1), p.2) s acc) acc).2 by
    exact this st.2 (st.1, []) (by simp [SortedSF])
  intro L
  induction L with
  | nil => intro acc h; exact h
  | cons hd tl ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · exact insertFin3_sorted _ _ _ _ (insertFin3_sorted _ _ _ _ h)
    · exact insertFin3_sorted _ _ _ _ h
    · exact insertFin3_sorted _ _ _ _ h

private theorem stepFin3_bounds {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5)
    (st : Fin3State) (fg : ℕ × ℕ) (bl ab : ℕ) :
    ∀ b ∈ (stepFin3 a d st fg bl ab).2,
      b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2 := by
  suffices ∀ (L : SFPos) (acc : Fin3State),
      (∀ b ∈ acc.2, b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2) →
      ∀ b ∈ (L.foldl (fun acc entry =>
        let p := entry.1; let s := entry.2
        if p == fg then
          insertFin3 a d (fg.1 + 1, fg.2) ab (insertFin3 a d (fg.1, fg.2 + 1) bl acc)
        else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
          insertFin3 a d (p.1, max p.2 (fg.2 + 1)) s acc
        else
          insertFin3 a d (max p.1 (fg.1 + 1), p.2) s acc) acc).2,
        b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2 by
    exact this st.2 (st.1, []) (by simp)
  intro L
  induction L with
  | nil => intro acc h; exact h
  | cons hd_e tl ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · exact insertFin3_bounds ha hd _ _ (insertFin3_bounds ha hd _ _ h)
    · exact insertFin3_bounds ha hd _ _ h
    · exact insertFin3_bounds ha hd _ _ h

/-! ### 4. Exact 3-Valued Base-1 Bisimulation (`Matches3`) -/

section Matches3Bisim

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- Exact 3-valued base-1 relational invariant connecting a non-terminal row `r : List α`
to a `Fin3State` `(hasDead, livePos)`. -/
def Matches3 (a d : ℕ) (r : List α) (st : Fin3State) : Prop :=
  ¬ IsTerminal a d r ∧
  SortedSF st.2 ∧
  (∀ b ∈ st.2, b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2) ∧
  (st.1 = true ↔ ∃ u : α, u ∉ r ∧ IsTerminal a d (r ++ [u])) ∧
  (∀ f g, f + 1 < a → g + 1 < d →
    min (Fiber r f g).ncard (cap1 a d f g) = lookupSF st.2 (f, g))

theorem matches3_exists_unused_iff {a d : ℕ} {r : List α} {st : Fin3State}
    (hm : Matches3 a d r st) :
    (∃ u : α, u ∉ r) ↔ (st.1 = true ∨ st.2 ≠ []) := by
  constructor
  · rintro ⟨u, hu⟩
    by_cases ht : IsTerminal a d (r ++ [u])
    · exact Or.inl (hm.2.2.2.1.mpr ⟨u, hu, ht⟩)
    · right
      have hlive : incEnd r u + 1 < a ∧ decEnd r u + 1 < d := by
        rw [isTerminal_append_singleton_iff hm.1] at ht; omega
      have hu_fib : u ∈ Fiber r (incEnd r u) (decEnd r u) := ⟨hu, rfl, rfl⟩
      have hpos : 1 ≤ (Fiber r (incEnd r u) (decEnd r u)).ncard := by
        have hne : (Fiber r (incEnd r u) (decEnd r u)).ncard ≠ 0 := fun hz =>
          Set.Nonempty.ne_empty ⟨u, hu_fib⟩ ((Set.ncard_eq_zero (Set.toFinite _)).mp hz)
        omega
      have hc : 1 ≤ cap1 a d (incEnd r u) (decEnd r u) := cap1_pos a d _ _
      have hlook := hm.2.2.2.2 (incEnd r u) (decEnd r u) hlive.1 hlive.2
      intro hemp; rw [hemp] at hlook; simp [lookupSF] at hlook; omega
  · rintro (hd | hne)
    · rcases hm.2.2.2.1.mp hd with ⟨u, hu, _⟩
      exact ⟨u, hu⟩
    · cases hst : st.2 with
      | nil => exact absurd hst hne
      | cons b rest =>
        have hb := hm.2.2.1 b (by rw [hst]; exact List.mem_cons_self)
        have hlook : lookupSF st.2 b.1 = b.2 := by rw [hst]; simp [lookupSF]
        have hmin := hm.2.2.2.2 b.1.1 b.1.2 hb.1 hb.2.1
        rw [hlook] at hmin
        have hcard : 1 ≤ (Fiber r b.1.1 b.1.2).ncard := by omega
        obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Fiber r b.1.1 b.1.2).ncard ≠ 0)
        exact ⟨u, hu.1⟩

/-- Core transition lemma for `stepFin3` (`a ≤ 9`, `d ≤ 5`): playing a live card
`v ∈ Fiber r fg.1 fg.2` matching capped base-1 split sizes `(bl, ab)` yields
`Matches3 a d (r ++ [v]) (stepFin3 a d st fg bl ab)`. -/
theorem matches3_stepFin3 {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5)
    {r : List α} {st : Fin3State} {fg : ℕ × ℕ} {v : α} {bl ab : ℕ}
    (hm : Matches3 a d r st) (hv : v ∈ Fiber r fg.1 fg.2)
    (hnt' : ¬ IsTerminal a d (r ++ [v]))
    (hbl : min {u ∈ Fiber r fg.1 fg.2 | u < v}.ncard (cap1 a d fg.1 (fg.2 + 1)) =
      min bl (cap1 a d fg.1 (fg.2 + 1)))
    (hab : min {u ∈ Fiber r fg.1 fg.2 | v < u}.ncard (cap1 a d (fg.1 + 1) fg.2) =
      min ab (cap1 a d (fg.1 + 1) fg.2)) :
    Matches3 a d (r ++ [v]) (stepFin3 a d st fg bl ab) := by
  have hlive_fg : fg.1 + 1 < a ∧ fg.2 + 1 < d := by
    rw [isTerminal_append_singleton_iff hm.1, hv.2.1, hv.2.2] at hnt'
    omega
  refine ⟨hnt', stepFin3_sorted a d st fg bl ab, stepFin3_bounds ha hd st fg bl ab, ?_, ?_⟩
  · -- Part A: `hasDead` invariant on `stepFin3`
    have hfold_hd : ∀ (L : SFPos) (acc : Fin3State),
        (∀ b ∈ L, b ∈ st.2) →
        ((L.foldl (fun acc entry =>
          let p := entry.1; let s := entry.2
          if p == fg then
            insertFin3 a d (fg.1 + 1, fg.2) ab (insertFin3 a d (fg.1, fg.2 + 1) bl acc)
          else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
            insertFin3 a d (p.1, max p.2 (fg.2 + 1)) s acc
          else
            insertFin3 a d (max p.1 (fg.1 + 1), p.2) s acc) acc).1 = true ↔
          acc.1 = true ∨
          ∃ b ∈ L, ∃ u ∈ Fiber r b.1.1 b.1.2, u ≠ v ∧ IsTerminal a d ((r ++ [v]) ++ [u])) := by
      intro L
      induction L with
      | nil => intro acc _; simp
      | cons entry tl ih =>
        intro acc hsub
        rcases entry with ⟨p, s⟩
        have hp_mem : (p, s) ∈ st.2 := hsub (p, s) List.mem_cons_self
        have hp_bnd := hm.2.2.1 (p, s) hp_mem
        have hp_look := lookupSF_eq_of_mem hm.2.1.nodup hp_mem
        have hp_card : min (Fiber r p.1 p.2).ncard (cap1 a d p.1 p.2) = s := by
          rw [← hp_look]; exact hm.2.2.2.2 p.1 p.2 hp_bnd.1 hp_bnd.2.1
        have hp_ne : (Fiber r p.1 p.2).Nonempty :=
          Set.nonempty_of_ncard_ne_zero (by omega)
        simp only [List.foldl_cons]
        rw [ih _ (fun b hb => hsub b (List.mem_cons_of_mem _ hb))]
        have hstep_hd : ((if p == fg then
              insertFin3 a d (fg.1 + 1, fg.2) ab (insertFin3 a d (fg.1, fg.2 + 1) bl acc)
            else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
              insertFin3 a d (p.1, max p.2 (fg.2 + 1)) s acc
            else
              insertFin3 a d (max p.1 (fg.1 + 1), p.2) s acc).1 = true) ↔
            acc.1 = true ∨ ∃ u ∈ Fiber r p.1 p.2, u ≠ v ∧ IsTerminal a d ((r ++ [v]) ++ [u]) := by
          split_ifs with h1 h2
          · have hp : p = fg := eq_of_beq h1
            subst p
            rw [fst_insertFin3, fst_insertFin3]
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_true_eq, decide_eq_false_iff_not]
            have hbl_ne : 0 < bl ↔ ∃ u ∈ Fiber r fg.1 fg.2, u < v := by
              have hcL := cap1_pos a d fg.1 (fg.2 + 1)
              constructor
              · intro hpos
                have hnc : {u ∈ Fiber r fg.1 fg.2 | u < v}.ncard ≠ 0 := by omega
                obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero hnc
                exact ⟨u, hu.1, hu.2⟩
              · rintro ⟨u, hu, huv⟩
                have hnc : 1 ≤ {u ∈ Fiber r fg.1 fg.2 | u < v}.ncard := by
                  have hne : {w ∈ Fiber r fg.1 fg.2 | w < v}.ncard ≠ 0 := fun hz =>
                    Set.Nonempty.ne_empty (⟨u, hu, huv⟩ : {w ∈ Fiber r fg.1 fg.2 | w < v}.Nonempty)
                      ((Set.ncard_eq_zero (Set.toFinite _)).mp hz)
                  omega
                omega
            have hab_ne : 0 < ab ↔ ∃ u ∈ Fiber r fg.1 fg.2, v < u := by
              have hcR := cap1_pos a d (fg.1 + 1) fg.2
              constructor
              · intro hpos
                have hnc : {u ∈ Fiber r fg.1 fg.2 | v < u}.ncard ≠ 0 := by omega
                obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero hnc
                exact ⟨u, hu.1, hu.2⟩
              · rintro ⟨u, hu, hvu⟩
                have hnc : 1 ≤ {u ∈ Fiber r fg.1 fg.2 | v < u}.ncard := by
                  have hne : {w ∈ Fiber r fg.1 fg.2 | v < w}.ncard ≠ 0 := fun hz =>
                    Set.Nonempty.ne_empty (⟨u, hu, hvu⟩ : {w ∈ Fiber r fg.1 fg.2 | v < w}.Nonempty)
                      ((Set.ncard_eq_zero (Set.toFinite _)).mp hz)
                  omega
                omega
            constructor
            · rintro ((hacc | ⟨hbl0, hdeadL⟩) | ⟨hab0, hdeadR⟩)
              · exact Or.inl hacc
              · right
                obtain ⟨u, hu, huv⟩ := hbl_ne.mp hbl0
                refine ⟨u, hu, ne_of_lt huv, ?_⟩
                rw [isTerminal_append_singleton_iff hnt', incEnd_append_singleton,
                  decEnd_append_singleton, ite_eq_right (not_lt.mpr (le_of_lt huv)),
                  ite_eq_left huv, hu.2.1, hu.2.2, hv.2.2]
                omega
              · right
                obtain ⟨u, hu, hvu⟩ := hab_ne.mp hab0
                refine ⟨u, hu, ne_of_gt hvu, ?_⟩
                rw [isTerminal_append_singleton_iff hnt', incEnd_append_singleton,
                  decEnd_append_singleton, ite_eq_left hvu,
                  ite_eq_right (not_lt.mpr (le_of_lt hvu)), hu.2.1, hu.2.2, hv.2.1]
                omega
            · rintro (hacc | ⟨u, hu, huv_ne, hterm⟩)
              · exact Or.inl (Or.inl hacc)
              · rw [isTerminal_append_singleton_iff hnt', incEnd_append_singleton,
                  decEnd_append_singleton] at hterm
                rcases lt_or_gt_of_ne huv_ne with huv | hvu
                · left; right
                  refine ⟨hbl_ne.mpr ⟨u, hu, huv⟩, ?_⟩
                  rw [ite_eq_right (not_lt.mpr (le_of_lt huv)), ite_eq_left huv, hu.2.1, hu.2.2, hv.2.2] at hterm
                  omega
                · right
                  refine ⟨hab_ne.mpr ⟨u, hu, hvu⟩, ?_⟩
                  rw [ite_eq_left hvu, ite_eq_right (not_lt.mpr (le_of_lt hvu)), hu.2.1, hu.2.2, hv.2.1] at hterm
                  omega
          · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            rw [fst_insertFin3]
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_true_eq, decide_eq_false_iff_not]
            constructor
            · rintro (hacc | ⟨_, hdead⟩)
              · exact Or.inl hacc
              · right
                rcases hp_ne with ⟨u, hu⟩
                have huv : u < v := fiber_order_of_ne hu hv hne h2.1 h2.2
                refine ⟨u, hu, ne_of_lt huv, ?_⟩
                rw [isTerminal_append_singleton_iff hnt', incEnd_append_singleton,
                  decEnd_append_singleton, ite_eq_right (not_lt.mpr (le_of_lt huv)), ite_eq_left huv,
                  hu.2.1, hu.2.2, hv.2.2]
                omega
            · rintro (hacc | ⟨u, hu, _, hterm⟩)
              · exact Or.inl hacc
              · right
                have huv : u < v := fiber_order_of_ne hu hv hne h2.1 h2.2
                rw [isTerminal_append_singleton_iff hnt', incEnd_append_singleton,
                  decEnd_append_singleton, ite_eq_right (not_lt.mpr (le_of_lt huv)), ite_eq_left huv,
                  hu.2.1, hu.2.2, hv.2.2] at hterm
                refine ⟨by omega, ?_⟩
                omega
          · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h2
            have hnot : ¬ (p.1 ≤ fg.1 ∧ fg.2 ≤ p.2) := fun ⟨a1, a2⟩ => h2 a1 a2
            rw [fst_insertFin3]
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_true_eq, decide_eq_false_iff_not]
            constructor
            · rintro (hacc | ⟨_, hdead⟩)
              · exact Or.inl hacc
              · right
                rcases hp_ne with ⟨u, hu⟩
                have hvu : v < u := by
                  have hne_uv : u ≠ v := fun heq => hne (by
                    subst heq; exact Prod.ext (hu.2.1.symm.trans hv.2.1) (hu.2.2.symm.trans hv.2.2))
                  rcases lt_or_gt_of_ne hne_uv with huv | hvu
                  · exact absurd ((fiber_lt_iff hu hv hne).mp huv) hnot
                  · exact hvu
                refine ⟨u, hu, ne_of_gt hvu, ?_⟩
                rw [isTerminal_append_singleton_iff hnt', incEnd_append_singleton,
                  decEnd_append_singleton, ite_eq_left hvu, ite_eq_right (not_lt.mpr (le_of_lt hvu)),
                  hu.2.1, hu.2.2, hv.2.1]
                omega
            · rintro (hacc | ⟨u, hu, _, hterm⟩)
              · exact Or.inl hacc
              · right
                have hvu : v < u := by
                  have hne_uv : u ≠ v := fun heq => hne (by
                    subst heq; exact Prod.ext (hu.2.1.symm.trans hv.2.1) (hu.2.2.symm.trans hv.2.2))
                  rcases lt_or_gt_of_ne hne_uv with huv | hvu
                  · exact absurd ((fiber_lt_iff hu hv hne).mp huv) hnot
                  · exact hvu
                rw [isTerminal_append_singleton_iff hnt', incEnd_append_singleton,
                  decEnd_append_singleton, ite_eq_left hvu, ite_eq_right (not_lt.mpr (le_of_lt hvu)),
                  hu.2.1, hu.2.2, hv.2.1] at hterm
                refine ⟨by omega, ?_⟩
                omega
        rw [hstep_hd]
        constructor
        · rintro ((hacc | ⟨u, hu, huv, ht⟩) | ⟨b, hbtl, u, hu, huv, ht⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨(p, s), List.mem_cons_self, u, hu, huv, ht⟩
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hbtl, u, hu, huv, ht⟩
        · rintro (hacc | ⟨b, hb, u, hu, huv, ht⟩)
          · exact Or.inl (Or.inl hacc)
          · rcases List.mem_cons.mp hb with rfl | hbtl
            · exact Or.inl (Or.inr ⟨u, hu, huv, ht⟩)
            · exact Or.inr ⟨b, hbtl, u, hu, huv, ht⟩
    unfold stepFin3
    rw [hfold_hd st.2 (st.1, []) (fun _ h => h)]
    dsimp only
    rw [hm.2.2.2.1]
    constructor
    · rintro (⟨u, hu, hterm⟩ | ⟨b, _, u, hu, huv_ne, hterm⟩)
      · have huv_ne : u ≠ v := fun heq => by subst heq; exact hnt' hterm
        refine ⟨u, ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hu, huv_ne⟩
        · rw [isTerminal_append_singleton_iff hm.1] at hterm
          rw [isTerminal_append_singleton_iff hnt', incEnd_append_singleton, decEnd_append_singleton]
          split_ifs <;> omega
      · refine ⟨u, ?_, hterm⟩
        simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hu.1, huv_ne⟩
    · rintro ⟨u, hu_not, hterm⟩
      have hu_r : u ∉ r := fun h => hu_not (List.mem_append_left [v] h)
      have huv_ne : u ≠ v := fun h => hu_not (List.mem_append_right r (by simp [h]))
      by_cases hdead_r : IsTerminal a d (r ++ [u])
      · exact Or.inl ⟨u, hu_r, hdead_r⟩
      · right
        have hu_live : incEnd r u + 1 < a ∧ decEnd r u + 1 < d := by
          rw [isTerminal_append_singleton_iff hm.1] at hdead_r; omega
        have hu_fib : u ∈ Fiber r (incEnd r u) (decEnd r u) := ⟨hu_r, rfl, rfl⟩
        have hpos : 1 ≤ (Fiber r (incEnd r u) (decEnd r u)).ncard := by
          have hne : (Fiber r (incEnd r u) (decEnd r u)).ncard ≠ 0 := fun hz =>
            Set.Nonempty.ne_empty ⟨u, hu_fib⟩ ((Set.ncard_eq_zero (Set.toFinite _)).mp hz)
          omega
        have hc := cap1_pos a d (incEnd r u) (decEnd r u)
        have hlook_pos : 1 ≤ lookupSF st.2 (incEnd r u, decEnd r u) := by
          have heq := hm.2.2.2.2 (incEnd r u) (decEnd r u) hu_live.1 hu_live.2
          omega
        exact ⟨((incEnd r u, decEnd r u), lookupSF st.2 (incEnd r u, decEnd r u)),
          mem_of_lookupSF_pos hlook_pos, u, hu_fib, huv_ne, hterm⟩
  · -- Part B: live fiber cardinalities on `stepFin3`
    intro f' g' hf' hg'
    let fg' : ℕ × ℕ := (f', g')
    let c' := cap1 a d f' g'
    have hlive' : fg'.1 + 1 < a ∧ fg'.2 + 1 < d := ⟨hf', hg'⟩
    have hins_step : ∀ (acc : Fin3State) (S_acc S_new : Set α) (q : ℕ × ℕ) (s c_new : ℕ),
        SortedSF acc.2 →
        (∀ b ∈ acc.2, b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2) →
        min S_acc.ncard c' = lookupSF acc.2 fg' →
        (q = fg' → c' ≤ c_new ∧ Disjoint S_acc S_new ∧ min S_new.ncard c_new = min s c_new) →
        min (S_acc ∪ if q = fg' then S_new else ∅).ncard c' =
          lookupSF (insertFin3 a d q s acc).2 fg' := by
      intro acc S_acc S_new q s c_new hs_acc hb_acc hacc hnew
      rw [lookupSF_insertFin3' ha hd q fg' s hs_acc hb_acc hlive']
      by_cases heq : q = fg'
      · simp only [heq, ↓reduceIte]
        rcases hnew heq with ⟨hle, hdisj, hSnew⟩
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        dsimp only [fg', c'] at hacc hle ⊢
        omega
      · simp only [heq, ↓reduceIte, Set.union_empty]
        exact hacc
    have hfold : ∀ (L : SFPos) (acc : Fin3State) (S_acc : Set α),
        SortedSF acc.2 →
        (∀ b ∈ acc.2, b.1.1 + 1 < a ∧ b.1.2 + 1 < d ∧ 1 ≤ b.2 ∧ b.2 ≤ cap1 a d b.1.1 b.1.2) →
        (L.map Prod.fst).Nodup →
        (∀ b ∈ L, b ∈ st.2) →
        min S_acc.ncard c' = lookupSF acc.2 fg' →
        (∀ b ∈ L, Disjoint S_acc (Fiber r b.1.1 b.1.2)) →
        min (S_acc ∪ ⋃ b ∈ L, base1Contrib r v fg fg' b.1).ncard c' =
          lookupSF (L.foldl (fun acc entry =>
            let p := entry.1; let s := entry.2
            if p == fg then
              insertFin3 a d (fg.1 + 1, fg.2) ab (insertFin3 a d (fg.1, fg.2 + 1) bl acc)
            else if p.1 ≤ fg.1 && fg.2 ≤ p.2 then
              insertFin3 a d (p.1, max p.2 (fg.2 + 1)) s acc
            else
              insertFin3 a d (max p.1 (fg.1 + 1), p.2) s acc) acc).2 fg' := by
      intro L
      induction L with
      | nil => intro acc S_acc _ _ _ _ hacc _; simpa using hacc
      | cons entry tl ih =>
        intro acc S_acc hs_acc hb_acc hnd_L hsub_L hacc hdisj_L
        rcases entry with ⟨p, s⟩
        simp only [List.map_cons, List.nodup_cons] at hnd_L
        have hp_mem : (p, s) ∈ st.2 := hsub_L (p, s) List.mem_cons_self
        have hp_bnd := hm.2.2.1 (p, s) hp_mem
        have hp_look := lookupSF_eq_of_mem hm.2.1.nodup hp_mem
        have hp_card : min (Fiber r p.1 p.2).ncard (cap1 a d p.1 p.2) = s := by
          rw [← hp_look]; exact hm.2.2.2.2 p.1 p.2 hp_bnd.1 hp_bnd.2.1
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
          have hs1 := insertFin3_sorted a d (fg.1, fg.2 + 1) bl hs_acc
          have hb1 := insertFin3_bounds ha hd (fg.1, fg.2 + 1) bl hb_acc
          have hs2 := insertFin3_sorted a d (fg.1 + 1, fg.2) ab hs1
          have hb2 := insertFin3_bounds ha hd (fg.1 + 1, fg.2) ab hb1
          have hstep1 := hins_step acc S_acc {u ∈ Fiber r fg.1 fg.2 | u < v}
            (fg.1, fg.2 + 1) bl (cap1 a d fg.1 (fg.2 + 1)) hs_acc hb_acc hacc (fun heq => by
              rcases Prod.mk.inj heq with ⟨r1, r2⟩
              dsimp only [c']
              exact ⟨by rw [r1, r2], hdisj_hd.mono_right (fun _ h => h.1), hbl⟩)
          have hdisj1 : Disjoint (S_acc ∪ if (fg.1, fg.2 + 1) = fg' then
              {u ∈ Fiber r fg.1 fg.2 | u < v} else ∅) {u ∈ Fiber r fg.1 fg.2 | v < u} := by
            refine Set.disjoint_union_left.mpr ⟨hdisj_hd.mono_right (fun _ h => h.1), ?_⟩
            split_ifs
            · exact Set.disjoint_left.mpr (fun _ h1' h2' => lt_asymm h1'.2 h2'.2)
            · exact Set.disjoint_left.mpr (fun _ h => h.elim)
          have hstep2 := hins_step (insertFin3 a d (fg.1, fg.2 + 1) bl acc)
            (S_acc ∪ if (fg.1, fg.2 + 1) = fg' then {u ∈ Fiber r fg.1 fg.2 | u < v} else ∅)
            {u ∈ Fiber r fg.1 fg.2 | v < u}
            (fg.1 + 1, fg.2) ab (cap1 a d (fg.1 + 1) fg.2) hs1 hb1 hstep1 (fun heq => by
              rcases Prod.mk.inj heq with ⟨r1, r2⟩
              dsimp only [c']
              exact ⟨by rw [r1, r2], hdisj1, hab⟩)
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
            (p.1, max p.2 (fg.2 + 1)) s (cap1 a d p.1 p.2) hs_acc hb_acc hacc (fun heq => by
              rcases Prod.mk.inj heq with ⟨r1, r2⟩
              dsimp only [c']
              refine ⟨?_, hdisj_hd, by rw [hp_card, Nat.min_eq_left hp_bnd.2.2.2]⟩
              rw [← r1, ← r2]; exact cap1_anti le_rfl (le_max_left _ _))
          have hset_eq : S_acc ∪ (if (p.1, max p.2 (fg.2 + 1)) = fg' then Fiber r p.1 p.2 else ∅) =
              S_acc ∪ base1Contrib r v fg fg' p := by
            simp [base1Contrib, hne, h2.1, h2.2]
          rw [hset_eq] at hstep
          exact ih _ _ (insertFin3_sorted _ _ _ _ hs_acc) (insertFin3_bounds ha hd _ _ hb_acc)
            hnd_L.2 (fun b hb => hsub_L b (List.mem_cons_of_mem _ hb)) hstep hdisj_tl
        · have hne : p ≠ fg := fun h => h1 (beq_iff_eq.mpr h)
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h2
          have hnot : ¬ (p.1 ≤ fg.1 ∧ fg.2 ≤ p.2) := fun ⟨a1, a2⟩ => h2 a1 a2
          have hstep := hins_step acc S_acc (Fiber r p.1 p.2)
            (max p.1 (fg.1 + 1), p.2) s (cap1 a d p.1 p.2) hs_acc hb_acc hacc (fun heq => by
              rcases Prod.mk.inj heq with ⟨r1, r2⟩
              dsimp only [c']
              refine ⟨?_, hdisj_hd, by rw [hp_card, Nat.min_eq_left hp_bnd.2.2.2]⟩
              rw [← r1, ← r2]; exact cap1_anti (le_max_left _ _) le_rfl)
          have hset_eq : S_acc ∪ (if (max p.1 (fg.1 + 1), p.2) = fg' then Fiber r p.1 p.2 else ∅) =
              S_acc ∪ base1Contrib r v fg fg' p := by
            simp [base1Contrib, hne, hnot]
          rw [hset_eq] at hstep
          exact ih _ _ (insertFin3_sorted _ _ _ _ hs_acc) (insertFin3_bounds ha hd _ _ hb_acc)
            hnd_L.2 (fun b hb => hsub_L b (List.mem_cons_of_mem _ hb)) hstep hdisj_tl
    have hmain := hfold st.2 (st.1, []) ∅ (by simp [SortedSF]) (by simp) hm.2.1.nodup (fun _ h => h)
      (by simp [lookupSF]) (fun _ _ => Set.disjoint_left.mpr (fun _ h => h.elim))
    have hfiber_eq : (∅ ∪ ⋃ b ∈ st.2, base1Contrib r v fg fg' b.1) = Fiber (r ++ [v]) f' g' := by
      rw [Set.empty_union, fiber_append_eq_biUnion (fg := fg) hv fg']
      ext u
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨⟨p, s⟩, _, hu⟩
        have hle : p.1 < f' + 1 ∧ p.2 < g' + 1 := by
          unfold base1Contrib at hu
          by_cases h1 : p = fg
          · subst h1; simp only [↓reduceIte] at hu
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
        have hp_live : pf + 1 < a ∧ pg + 1 < d := by omega
        have hcard_pos : 1 ≤ (Fiber r pf pg).ncard := by
          have hne : (Fiber r pf pg).ncard ≠ 0 := fun hz =>
            Set.Nonempty.ne_empty ⟨u, hu_fib⟩ ((Set.ncard_eq_zero (Set.toFinite _)).mp hz)
          omega
        have hc := cap1_pos a d pf pg
        have hlook_pos : 1 ≤ lookupSF st.2 (pf, pg) := by
          have heq := hm.2.2.2.2 pf pg hp_live.1 hp_live.2
          omega
        exact ⟨((pf, pg), lookupSF st.2 (pf, pg)), mem_of_lookupSF_pos hlook_pos, hu⟩
    rwa [hfiber_eq] at hmain

/-- Forward bisimulation for 3-valued `Matches3` (`a ≤ 9`, `d ≤ 5`): every safe card `v ∉ r`
transitions to a state in `allMovesFin3 a d st`. -/
theorem matches3_forward {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5)
    {r : List α} {st : Fin3State} (hm : Matches3 a d r st)
    {v : α} (hv : v ∉ r) (hnt' : ¬ IsTerminal a d (r ++ [v])) :
    ∃ q ∈ allMovesFin3 a d st, Matches3 a d (r ++ [v]) q := by
  let f := incEnd r v
  let g := decEnd r v
  have hlive : f + 1 < a ∧ g + 1 < d := by
    rw [isTerminal_append_singleton_iff hm.1] at hnt'; omega
  have hv_fib : v ∈ Fiber r f g := ⟨hv, rfl, rfl⟩
  have hfin_fg : (Fiber r f g).Finite := Set.toFinite _
  have hcard_pos : 1 ≤ (Fiber r f g).ncard := by
    have hne : (Fiber r f g).ncard ≠ 0 := fun hz =>
      Set.Nonempty.ne_empty ⟨v, hv_fib⟩ ((Set.ncard_eq_zero hfin_fg).mp hz)
    omega
  have hc_fg := cap1_pos a d f g
  set s := lookupSF st.2 (f, g)
  have hs_eq : min (Fiber r f g).ncard (cap1 a d f g) = s := hm.2.2.2.2 f g hlive.1 hlive.2
  have hs_pos : 1 ≤ s := by omega
  have hmem_pos : ((f, g), s) ∈ st.2 := mem_of_lookupSF_pos hs_pos
  set cL := cap1 a d f (g + 1)
  set cR := cap1 a d (f + 1) g
  have hrec : cap1 a d f g = cL + cR + 1 := by
    have := cap1_recurrence hlive.1 hlive.2
    dsimp only [cL, cR]; omega
  have hsum := finite_split_card hfin_fg hv_fib
  set i := {u ∈ Fiber r f g | u < v}.ncard
  set j := {u ∈ Fiber r f g | v < u}.ncard
  have hex : ∃ i' < s, min i' cL = min i cL ∧ min (s - 1 - i') cR = min j cR := by
    by_cases hlt : (Fiber r f g).ncard < cL + cR + 1
    · have hs_val : s = (Fiber r f g).ncard := by omega
      exact ⟨i, by omega, rfl, by congr 1; omega⟩
    · have hs_val : s = cL + cR + 1 := by omega
      by_cases hi : i < cL
      · exact ⟨i, by omega, rfl, by omega⟩
      · by_cases hj : j < cR
        · exact ⟨s - 1 - j, by omega, by omega, by omega⟩
        · exact ⟨cL, by omega, by omega, by omega⟩
  rcases hex with ⟨i', hi', h1, h2⟩
  refine ⟨stepFin3 a d st (f, g) (min i' cL) (min (s - 1 - i') cR), ?_, ?_⟩
  · apply mem_allMovesFin3 hmem_pos
    rw [cap1Fast_eq ha hd, cap1Fast_eq ha hd]
    simp only [splitsFin3, List.mem_map, List.mem_range]
    exact ⟨i', hi', rfl⟩
  · exact matches3_stepFin3 ha hd hm hv_fib hnt'
      (by dsimp only; change min i cL = min (min i' cL) cL; rw [← h1, Nat.min_assoc, Nat.min_self])
      (by dsimp only; change min j cR = min (min (s - 1 - i') cR) cR; rw [← h2, Nat.min_assoc, Nat.min_self])

/-- Backward bisimulation for 3-valued `Matches3` (`a ≤ 9`, `d ≤ 5`): any legal split
`(bl, ab) ∈ splitsFin3` at an existing live block `(fg, s) ∈ st.2` is realized by a safe unused card `v ∉ r`. -/
theorem matches3_backward {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5)
    {r : List α} {st : Fin3State} (hm : Matches3 a d r st)
    {fg : ℕ × ℕ} {s bl ab : ℕ}
    (hs_eq : lookupSF st.2 fg = s) (hs_pos : 1 ≤ s)
    (hsp : (bl, ab) ∈ splitsFin3 (cap1Fast a d fg.1 (fg.2 + 1)) (cap1Fast a d (fg.1 + 1) fg.2) s) :
    ∃ v : α, v ∉ r ∧ ¬ IsTerminal a d (r ++ [v]) ∧
      Matches3 a d (r ++ [v]) (stepFin3 a d st fg bl ab) := by
  have hmem_pos : (fg, s) ∈ st.2 := by rw [← hs_eq]; exact mem_of_lookupSF_pos (by rw [hs_eq]; exact hs_pos)
  have hs_bnd := hm.2.2.1 (fg, s) hmem_pos
  have hlive : fg.1 + 1 < a ∧ fg.2 + 1 < d := ⟨hs_bnd.1, hs_bnd.2.1⟩
  have hmin_s : min (Fiber r fg.1 fg.2).ncard (cap1 a d fg.1 fg.2) = s := by
    rw [← hs_eq]; exact hm.2.2.2.2 fg.1 fg.2 hlive.1 hlive.2
  have hfin_fg : (Fiber r fg.1 fg.2).Finite := Set.toFinite _
  set cL := cap1 a d fg.1 (fg.2 + 1)
  set cR := cap1 a d (fg.1 + 1) fg.2
  have hrec : cap1 a d fg.1 fg.2 = cL + cR + 1 := by
    have := cap1_recurrence hlive.1 hlive.2
    dsimp only [cL, cR]; omega
  rw [cap1Fast_eq ha hd, cap1Fast_eq ha hd] at hsp
  simp only [splitsFin3, List.mem_map, List.mem_range, Prod.mk.injEq] at hsp
  rcases hsp with ⟨i, hi, rfl, rfl⟩
  have hex_idx : ∃ idx < (Fiber r fg.1 fg.2).ncard,
      min idx cL = min i cL ∧ min ((Fiber r fg.1 fg.2).ncard - 1 - idx) cR = min (s - 1 - i) cR := by
    by_cases hlt : (Fiber r fg.1 fg.2).ncard < cL + cR + 1
    · have hs_val : s = (Fiber r fg.1 fg.2).ncard := by omega
      exact ⟨i, by omega, rfl, by congr 1; omega⟩
    · have hs_val : s = cL + cR + 1 := by omega
      by_cases hil : i ≤ cL
      · exact ⟨i, by omega, rfl, by omega⟩
      · exact ⟨(Fiber r fg.1 fg.2).ncard - 1 - (s - 1 - i), by omega, by omega, by omega⟩
  rcases hex_idx with ⟨idx, hidx, h1, h2⟩
  obtain ⟨v, hv_fib, hlt_card, hgt_card⟩ := exists_ith_of_finite hfin_fg hidx
  have hnt' : ¬ IsTerminal a d (r ++ [v]) := by
    rw [isTerminal_append_singleton_iff hm.1, hv_fib.2.1, hv_fib.2.2]; omega
  refine ⟨v, hv_fib.1, hnt', ?_⟩
  exact matches3_stepFin3 ha hd hm hv_fib hnt'
    (by rw [hlt_card]; omega) (by rw [hgt_card]; omega)

/-- Empty-row realization on `Fin n` (`1 ≤ n`, `2 ≤ a`, `2 ≤ d`). -/
theorem matches3_nil_fin {a d n : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    Matches3 a d ([] : List (Fin n)) (false, [((0, 0), min n (cap1 a d 0 0))]) := by
  have hc := cap1_pos a d 0 0
  refine ⟨not_isTerminal_nil (by omega) (by omega), by simp [SortedSF], ?_, ?_, ?_⟩
  · intro b hb
    simp only [List.mem_singleton] at hb; subst hb; dsimp only
    exact ⟨by omega, by omega, by omega, Nat.min_le_right _ _⟩
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro u _
    rw [isTerminal_append_singleton_iff (not_isTerminal_nil (by omega) (by omega)),
      incEnd_nil, decEnd_nil]
    omega
  · intro f g hf hg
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
        simp only [Fiber, Set.mem_ofPred_eq, incEnd_nil, decEnd_nil, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, h1, h2⟩; exact h0 ⟨h1.symm, h2.symm⟩
      rw [hemp, Set.ncard_empty, Nat.zero_min]

end Matches3Bisim

/-! ### 5. Pure-Kernel `BinTree` Checkers for `N`, `P`, and `D` Outcomes -/

/-- Decode a bit-packed `Nat` move witness `w = (((target * 16 + f) * 16 + g) * 512 + bl) * 512 + ab`. -/
def decodeMoveFin3 (w : ℕ) : (ℕ × ℕ) × ℕ × ℕ × ℕ :=
  let ab := w % 512
  let w1 := w / 512
  let bl := w1 % 512
  let w2 := w1 / 512
  let g := w2 % 16
  let w3 := w2 / 16
  let f := w3 % 16
  let target := w3 / 16
  ((f, g), bl, ab, target)

/-- Verify a single packed move witness `w` from `q` into `tbl`. -/
def checkFin3Reply (a d : ℕ) (tbl : BinTree Fin3State) (q : Fin3State) (w : ℕ) : Bool :=
  let (fg, bl, ab, target) := decodeMoveFin3 w
  let s := lookupSF q.2 fg
  decide (1 ≤ s) &&
  isValidSplitFin3 (cap1Fast a d fg.1 (fg.2 + 1)) (cap1Fast a d (fg.1 + 1) fg.2) s bl ab &&
  match tbl.get? target with
  | some ppos => stepFin3 a d q fg bl ab == ppos
  | none => false

/-- Check 1-to-1 witnesses for a list of deduplicated child states (P-table mode). -/
def checkFin3Replies (a d : ℕ) (tbl : BinTree Fin3State) : List Fin3State → List ℕ → Bool
  | [], [] => true
  | q :: qs, w :: ws => checkFin3Reply a d tbl q w && checkFin3Replies a d tbl qs ws
  | _, _ => false

/-- Check a single P-node in a 3-valued P-table: must be non-exhausted (`hasDead ∨ live ≠ []`)
and every safe move must have a verified reply into `tbl`. -/
def checkPNodeFin3 (a d : ℕ) (tbl : BinTree Fin3State) (st : Fin3State) (ws : List ℕ) : Bool :=
  (st.1 || !st.2.isEmpty) &&
  checkFin3Replies a d tbl (dedupList (allMovesFin3 a d st)) ws

/-- Check a `BinTree` shard of 3-valued P-nodes against the shared `rootTable`. -/
def checkPTreeFin3 (a d : ℕ) (rootTable : BinTree Fin3State) :
    BinTree Fin3State → BinTree (List ℕ) → Bool
  | .empty, .empty => true
  | .node st sl sr, .node ws wl wr =>
    checkPNodeFin3 a d rootTable st ws &&
    checkPTreeFin3 a d rootTable sl wl &&
    checkPTreeFin3 a d rootTable sr wr
  | _, _ => false

/-- Verify a single NonW reply witness `w` (`0` = child `q` is exhausted `(false, [])`;
`w = packed + 1` = safe move into `nwTable`). -/
def checkNonWReplyFin3 (a d : ℕ) (nwTable : BinTree Fin3State) (q : Fin3State) (w : ℕ) : Bool :=
  if w == 0 then
    !q.1 && q.2.isEmpty
  else
    checkFin3Reply a d nwTable q (w - 1)

/-- Check 1-to-1 witnesses in NonW-table mode. -/
def checkNonWRepliesFin3 (a d : ℕ) (nwTable : BinTree Fin3State) : List Fin3State → List ℕ → Bool
  | [], [] => true
  | q :: qs, w :: ws => checkNonWReplyFin3 a d nwTable q w && checkNonWRepliesFin3 a d nwTable qs ws
  | _, _ => false

/-- Check a single NonW-node (`P` or `D`): every safe move is either exhausted or has a safe reply into `nwTable`. -/
def checkNonWNodeFin3 (a d : ℕ) (nwTable : BinTree Fin3State) (st : Fin3State) (ws : List ℕ) : Bool :=
  checkNonWRepliesFin3 a d nwTable (dedupList (allMovesFin3 a d st)) ws

/-- Check a `BinTree` shard of NonW-nodes against the shared `rootTable`. -/
def checkNonWTreeFin3 (a d : ℕ) (rootTable : BinTree Fin3State) :
    BinTree Fin3State → BinTree (List ℕ) → Bool
  | .empty, .empty => true
  | .node st sl sr, .node ws wl wr =>
    checkNonWNodeFin3 a d rootTable st ws &&
    checkNonWTreeFin3 a d rootTable sl wl &&
    checkNonWTreeFin3 a d rootTable sr wr
  | _, _ => false

private theorem checkPTreeFin3_get? {a d : ℕ} {rootTable t : BinTree Fin3State}
    {wt : BinTree (List ℕ)} (h : checkPTreeFin3 a d rootTable t wt = true) :
    ∀ {i : ℕ} {st : Fin3State}, t.get? i = some st →
      ∃ ws : List ℕ, checkPNodeFin3 a d rootTable st ws = true := by
  induction t generalizing wt with
  | empty => intro i st hg; simp [BinTree.get?] at hg
  | node p pl pr ihl ihr =>
    cases wt with
    | empty => simp [checkPTreeFin3] at h
    | node ws wl wr =>
      simp only [checkPTreeFin3, Bool.and_eq_true] at h
      intro i st hg
      cases i with
      | zero => simp only [BinTree.get?, Option.some.injEq] at hg; subst hg; exact ⟨ws, h.1.1⟩
      | succ n =>
        simp only [BinTree.get?] at hg
        split_ifs at hg
        · exact ihl h.1.2 hg
        · exact ihr h.2 hg

private theorem checkNonWTreeFin3_get? {a d : ℕ} {rootTable t : BinTree Fin3State}
    {wt : BinTree (List ℕ)} (h : checkNonWTreeFin3 a d rootTable t wt = true) :
    ∀ {i : ℕ} {st : Fin3State}, t.get? i = some st →
      ∃ ws : List ℕ, checkNonWNodeFin3 a d rootTable st ws = true := by
  induction t generalizing wt with
  | empty => intro i st hg; simp [BinTree.get?] at hg
  | node p pl pr ihl ihr =>
    cases wt with
    | empty => simp [checkNonWTreeFin3] at h
    | node ws wl wr =>
      simp only [checkNonWTreeFin3, Bool.and_eq_true] at h
      intro i st hg
      cases i with
      | zero => simp only [BinTree.get?, Option.some.injEq] at hg; subst hg; exact ⟨ws, h.1.1⟩
      | succ n =>
        simp only [BinTree.get?] at hg
        split_ifs at hg
        · exact ihl h.1.2 hg
        · exact ihr h.2 hg

private theorem checkFin3Replies_spec {a d : ℕ} {tbl : BinTree Fin3State}
    {qs : List Fin3State} {ws : List ℕ}
    (h : checkFin3Replies a d tbl qs ws = true) {q : Fin3State} (hq : q ∈ qs) :
    ∃ w : ℕ, checkFin3Reply a d tbl q w = true := by
  induction qs generalizing ws with
  | nil => simp at hq
  | cons q0 qs' ih =>
    cases ws with
    | nil => simp [checkFin3Replies] at h
    | cons w0 ws' =>
      simp only [checkFin3Replies, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨w0, h.1⟩
      · exact ih h.2 hq

private theorem checkNonWRepliesFin3_spec {a d : ℕ} {tbl : BinTree Fin3State}
    {qs : List Fin3State} {ws : List ℕ}
    (h : checkNonWRepliesFin3 a d tbl qs ws = true) {q : Fin3State} (hq : q ∈ qs) :
    ∃ w : ℕ, checkNonWReplyFin3 a d tbl q w = true := by
  induction qs generalizing ws with
  | nil => simp at hq
  | cons q0 qs' ih =>
    cases ws with
    | nil => simp [checkNonWRepliesFin3] at h
    | cons w0 ws' =>
      simp only [checkNonWRepliesFin3, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨w0, h.1⟩
      · exact ih h.2 hq

private theorem checkFin3Reply_step {α : Type*} [LinearOrder α] [Fintype α]
    {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5) {tbl : BinTree Fin3State}
    {r : List α} {q : Fin3State} (hm : Matches3 a d r q)
    {w : ℕ} (hw : checkFin3Reply a d tbl q w = true) :
    ∃ (u : α) (tid : ℕ) (ppos : Fin3State),
      u ∉ r ∧ ¬ IsTerminal a d (r ++ [u]) ∧
      tbl.get? tid = some ppos ∧ Matches3 a d (r ++ [u]) ppos := by
  unfold checkFin3Reply at hw
  dsimp only at hw
  set dec := decodeMoveFin3 w
  set fg := dec.1; set bl := dec.2.1; set ab := dec.2.2.1; set target := dec.2.2.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hs_pos, hsp_b⟩, ht_match⟩
  cases hget : tbl.get? target with
  | none => simp [hget] at ht_match
  | some ppos =>
    simp only [hget, beq_iff_eq] at ht_match
    have hsp := isValidSplitFin3_sound hsp_b
    obtain ⟨u, hu, hnt', hm'⟩ := matches3_backward ha hd hm rfl hs_pos hsp
    rw [ht_match] at hm'
    exact ⟨u, target, ppos, hu, hnt', hget, hm'⟩

/-- Pure-kernel soundness of a verified 3-valued `P`-table (`a ≤ 9`, `d ≤ 5`, `r.Nodup`):
every table entry satisfies `Misere3Loss`. -/
theorem pOnlyFin3_loss {α : Type*} [LinearOrder α] [Fintype α]
    {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5) {pTable : BinTree Fin3State}
    {wTree : BinTree (List ℕ)} (hcert : checkPTreeFin3 a d pTable pTable wTree = true)
    {r : List α} (hnd : r.Nodup)
    {idx : ℕ} {st : Fin3State} (hget : pTable.get? idx = some st) (hm : Matches3 a d r st) :
    Misere3Loss a d r := by
  suffices ∀ k : ℕ, ∀ r : List α, r.Nodup → Fintype.card α - r.length ≤ k →
      ∀ idx st, pTable.get? idx = some st → Matches3 a d r st → Misere3Loss a d r by
    exact this (Fintype.card α - r.length) r hnd le_rfl idx st hget hm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r hnd hlen idx st hget hm
    obtain ⟨ws, hws⟩ := checkPTreeFin3_get? hcert hget
    simp only [checkPNodeFin3, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hws
    have hne : ∃ v : α, v ∉ r := (matches3_exists_unused_iff hm).mpr hws.1
    refine Misere3Loss.mk hne (fun v hv hnt1 => ?_)
    obtain ⟨q, hq_mem, hm1⟩ := matches3_forward ha hd hm hv hnt1
    obtain ⟨w, hw⟩ := checkFin3Replies_spec hws.2 (mem_dedupList hq_mem)
    obtain ⟨u, tid, ppos, hu, hnt2, hgetp, hm2⟩ := checkFin3Reply_step ha hd hm1 hw
    have hnd1 : (r ++ [v]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton v, fun y hy z hz => by
        simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
    have hnd2 : ((r ++ [v]) ++ [u]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd1, List.nodup_singleton u, fun y hy z hz => by
        simp only [List.mem_singleton] at hz; subst hz; exact fun h => hu (h ▸ hy)⟩
    have hlen_le : ((r ++ [v]) ++ [u]).length ≤ Fintype.card α := by
      have hsub : ((r ++ [v]) ++ [u]).toFinset ⊆ Finset.univ := Finset.subset_univ _
      have hc1 := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd2, Finset.card_univ] at hc1
      exact hc1
    have hlt_k : Fintype.card α - ((r ++ [v]) ++ [u]).length < k := by
      simp only [List.length_append, List.length_singleton] at hlen_le hlen ⊢; omega
    exact Misere3Win.mk u hu hnt2 (ih _ hlt_k ((r ++ [v]) ++ [u]) hnd2 le_rfl tid ppos hgetp hm2)

/-- Pure-kernel soundness for `Misere3Win` (`a ≤ 9`, `d ≤ 5`, `r.Nodup`) via ONE packed
opening move into a verified 3-valued `P`-table. -/
theorem pOnlyFin3_win {α : Type*} [LinearOrder α] [Fintype α]
    {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5) {pTable : BinTree Fin3State}
    {wTree : BinTree (List ℕ)} (hcert : checkPTreeFin3 a d pTable pTable wTree = true)
    {r : List α} (hnd : r.Nodup) {rootSt : Fin3State} (hm : Matches3 a d r rootSt)
    {w : ℕ} (hw : checkFin3Reply a d pTable rootSt w = true) :
    Misere3Win a d r := by
  obtain ⟨v, tid, ppos, hv, hnt1, hgetp, hm1⟩ := checkFin3Reply_step ha hd hm hw
  have hnd1 : (r ++ [v]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton v, fun y hy z hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
  exact Misere3Win.mk v hv hnt1 (pOnlyFin3_loss ha hd hcert hnd1 hgetp hm1)

/-- Pure-kernel soundness of a verified NonW-table (`a ≤ 9`, `d ≤ 5`, `r.Nodup`):
every table entry satisfies `¬ Misere3Win`. -/
theorem nonWFin3_not_win {α : Type*} [LinearOrder α] [Fintype α]
    {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5) {nwTable : BinTree Fin3State}
    {wTree : BinTree (List ℕ)} (hcert : checkNonWTreeFin3 a d nwTable nwTable wTree = true)
    {r : List α} (hnd : r.Nodup)
    {idx : ℕ} {st : Fin3State} (hget : nwTable.get? idx = some st) (hm : Matches3 a d r st) :
    ¬ Misere3Win a d r := by
  suffices ∀ k : ℕ, ∀ r : List α, r.Nodup → Fintype.card α - r.length ≤ k →
      ∀ idx st, nwTable.get? idx = some st → Matches3 a d r st → ¬ Misere3Win a d r by
    exact this (Fintype.card α - r.length) r hnd le_rfl idx st hget hm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r hnd hlen idx st hget hm hwin
    cases hwin with
    | mk v hv hnt1 hloss1 =>
      obtain ⟨ws, hws⟩ := checkNonWTreeFin3_get? hcert hget
      obtain ⟨q, hq_mem, hm1⟩ := matches3_forward ha hd hm hv hnt1
      obtain ⟨w, hw⟩ := checkNonWRepliesFin3_spec hws (mem_dedupList hq_mem)
      unfold checkNonWReplyFin3 at hw
      split_ifs at hw with hw0
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hw
        cases hloss1 with
        | mk hne1 _ =>
          have := (matches3_exists_unused_iff hm1).mp hne1
          rcases this with hd1 | hne2
          · rw [hw.1] at hd1; cases hd1
          · exact hne2 hw.2
      · obtain ⟨u, tid, ppos, hu, hnt2, hgetp, hm2⟩ := checkFin3Reply_step ha hd hm1 hw
        cases hloss1 with
        | mk _ hwin1 =>
          have hwin2 := hwin1 u hu hnt2
          have hnd1 : (r ++ [v]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnd, List.nodup_singleton v, fun y hy z hz => by
              simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
          have hnd2 : ((r ++ [v]) ++ [u]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnd1, List.nodup_singleton u, fun y hy z hz => by
              simp only [List.mem_singleton] at hz; subst hz; exact fun h => hu (h ▸ hy)⟩
          have hlen_le : ((r ++ [v]) ++ [u]).length ≤ Fintype.card α := by
            have hsub : ((r ++ [v]) ++ [u]).toFinset ⊆ Finset.univ := Finset.subset_univ _
            have hc1 := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup hnd2, Finset.card_univ] at hc1
            exact hc1
          have hlt_k : Fintype.card α - ((r ++ [v]) ++ [u]).length < k := by
            simp only [List.length_append, List.length_singleton] at hlen_le hlen ⊢; omega
          exact ih _ hlt_k ((r ++ [v]) ++ [u]) hnd2 le_rfl tid ppos hgetp hm2 hwin2

/-- Pure-kernel soundness for `Misere3Draw` (`a ≤ 9`, `d ≤ 5`, `r.Nodup`): if `st` is in
`nwTable` (`¬ Misere3Win`) AND has a verified NonW opening witness (`¬ Misere3Loss`), then
`Misere3Draw a d r`. -/
theorem nonWFin3_draw {α : Type*} [LinearOrder α] [Fintype α]
    {a d : ℕ} (ha : a ≤ 9) (hd : d ≤ 5) {nwTable : BinTree Fin3State}
    {wTree : BinTree (List ℕ)} (hcert : checkNonWTreeFin3 a d nwTable nwTable wTree = true)
    {r : List α} (hnd : r.Nodup)
    {idx : ℕ} {st : Fin3State} (hget : nwTable.get? idx = some st) (hm : Matches3 a d r st)
    {w : ℕ} (hw : checkNonWReplyFin3 a d nwTable st w = true) :
    Misere3Draw a d r := by
  refine ⟨nonWFin3_not_win ha hd hcert hnd hget hm, fun hloss => ?_⟩
  unfold checkNonWReplyFin3 at hw
  split_ifs at hw with hw0
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hw
    cases hloss with
    | mk hne _ =>
      rcases (matches3_exists_unused_iff hm).mp hne with hd1 | hne2
      · rw [hw.1] at hd1; cases hd1
      · exact hne2 hw.2
  · obtain ⟨v, tid, ppos, hv, hnt1, hgetp, hm1⟩ := checkFin3Reply_step ha hd hm hw
    cases hloss with
    | mk _ hwin =>
      have hnd1 : (r ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton v, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
      exact nonWFin3_not_win ha hd hcert hnd1 hgetp hm1 (hwin v hv hnt1)

/-! ### 6. Shard Composition Helpers for `checkPTreeFin3` and `checkNonWTreeFin3` -/

theorem checkPTreeFin3_node2 {a d : ℕ} {root : BinTree Fin3State}
    {p : Fin3State} {pl pr : BinTree Fin3State}
    {w : List ℕ} {wl wr : BinTree (List ℕ)}
    (h0 : checkPNodeFin3 a d root p w = true)
    (hl : checkPTreeFin3 a d root pl wl = true)
    (hr : checkPTreeFin3 a d root pr wr = true) :
    checkPTreeFin3 a d root (.node p pl pr) (.node w wl wr) = true := by
  simp [checkPTreeFin3, h0, hl, hr]

theorem checkPTreeFin3_node4 {a d : ℕ} {root : BinTree Fin3State}
    {p pL pR : Fin3State} {pLL pLR pRL pRR : BinTree Fin3State}
    {w wL wR : List ℕ} {wLL wLR wRL wRR : BinTree (List ℕ)}
    (h0 : checkPNodeFin3 a d root p w = true)
    (hL : checkPNodeFin3 a d root pL wL = true)
    (hR : checkPNodeFin3 a d root pR wR = true)
    (hLL : checkPTreeFin3 a d root pLL wLL = true)
    (hLR : checkPTreeFin3 a d root pLR wLR = true)
    (hRL : checkPTreeFin3 a d root pRL wRL = true)
    (hRR : checkPTreeFin3 a d root pRR wRR = true) :
    checkPTreeFin3 a d root
      (.node p (.node pL pLL pLR) (.node pR pRL pRR))
      (.node w (.node wL wLL wLR) (.node wR wRL wRR)) = true :=
  checkPTreeFin3_node2 h0
    (checkPTreeFin3_node2 hL hLL hLR)
    (checkPTreeFin3_node2 hR hRL hRR)

theorem checkPTreeFin3_node8 {a d : ℕ} {root : BinTree Fin3State}
    {p pL pR pLL pLR pRL pRR : Fin3State}
    {p0 p1 p2 p3 p4 p5 p6 p7 : BinTree Fin3State}
    {w wL wR wLL wLR wRL wRR : List ℕ}
    {w0 w1 w2 w3 w4 w5 w6 w7 : BinTree (List ℕ)}
    (h0 : checkPNodeFin3 a d root p w = true)
    (hL : checkPNodeFin3 a d root pL wL = true)
    (hR : checkPNodeFin3 a d root pR wR = true)
    (hLL : checkPNodeFin3 a d root pLL wLL = true)
    (hLR : checkPNodeFin3 a d root pLR wLR = true)
    (hRL : checkPNodeFin3 a d root pRL wRL = true)
    (hRR : checkPNodeFin3 a d root pRR wRR = true)
    (s0 : checkPTreeFin3 a d root p0 w0 = true)
    (s1 : checkPTreeFin3 a d root p1 w1 = true)
    (s2 : checkPTreeFin3 a d root p2 w2 = true)
    (s3 : checkPTreeFin3 a d root p3 w3 = true)
    (s4 : checkPTreeFin3 a d root p4 w4 = true)
    (s5 : checkPTreeFin3 a d root p5 w5 = true)
    (s6 : checkPTreeFin3 a d root p6 w6 = true)
    (s7 : checkPTreeFin3 a d root p7 w7 = true) :
    checkPTreeFin3 a d root
      (.node p (.node pL (.node pLL p0 p1) (.node pLR p2 p3))
               (.node pR (.node pRL p4 p5) (.node pRR p6 p7)))
      (.node w (.node wL (.node wLL w0 w1) (.node wLR w2 w3))
               (.node wR (.node wRL w4 w5) (.node wRR w6 w7))) = true :=
  checkPTreeFin3_node2 h0
    (checkPTreeFin3_node4 hL hLL hLR s0 s1 s2 s3)
    (checkPTreeFin3_node4 hR hRL hRR s4 s5 s6 s7)

theorem checkNonWTreeFin3_node2 {a d : ℕ} {root : BinTree Fin3State}
    {p : Fin3State} {pl pr : BinTree Fin3State}
    {w : List ℕ} {wl wr : BinTree (List ℕ)}
    (h0 : checkNonWNodeFin3 a d root p w = true)
    (hl : checkNonWTreeFin3 a d root pl wl = true)
    (hr : checkNonWTreeFin3 a d root pr wr = true) :
    checkNonWTreeFin3 a d root (.node p pl pr) (.node w wl wr) = true := by
  simp [checkNonWTreeFin3, h0, hl, hr]

theorem checkNonWTreeFin3_node4 {a d : ℕ} {root : BinTree Fin3State}
    {p pL pR : Fin3State} {pLL pLR pRL pRR : BinTree Fin3State}
    {w wL wR : List ℕ} {wLL wLR wRL wRR : BinTree (List ℕ)}
    (h0 : checkNonWNodeFin3 a d root p w = true)
    (hL : checkNonWNodeFin3 a d root pL wL = true)
    (hR : checkNonWNodeFin3 a d root pR wR = true)
    (hLL : checkNonWTreeFin3 a d root pLL wLL = true)
    (hLR : checkNonWTreeFin3 a d root pLR wLR = true)
    (hRL : checkNonWTreeFin3 a d root pRL wRL = true)
    (hRR : checkNonWTreeFin3 a d root pRR wRR = true) :
    checkNonWTreeFin3 a d root
      (.node p (.node pL pLL pLR) (.node pR pRL pRR))
      (.node w (.node wL wLL wLR) (.node wR wRL wRR)) = true :=
  checkNonWTreeFin3_node2 h0
    (checkNonWTreeFin3_node2 hL hLL hLR)
    (checkNonWTreeFin3_node2 hR hRL hRR)

theorem checkNonWTreeFin3_node8 {a d : ℕ} {root : BinTree Fin3State}
    {p pL pR pLL pLR pRL pRR : Fin3State}
    {p0 p1 p2 p3 p4 p5 p6 p7 : BinTree Fin3State}
    {w wL wR wLL wLR wRL wRR : List ℕ}
    {w0 w1 w2 w3 w4 w5 w6 w7 : BinTree (List ℕ)}
    (h0 : checkNonWNodeFin3 a d root p w = true)
    (hL : checkNonWNodeFin3 a d root pL wL = true)
    (hR : checkNonWNodeFin3 a d root pR wR = true)
    (hLL : checkNonWNodeFin3 a d root pLL wLL = true)
    (hLR : checkNonWNodeFin3 a d root pLR wLR = true)
    (hRL : checkNonWNodeFin3 a d root pRL wRL = true)
    (hRR : checkNonWNodeFin3 a d root pRR wRR = true)
    (s0 : checkNonWTreeFin3 a d root p0 w0 = true)
    (s1 : checkNonWTreeFin3 a d root p1 w1 = true)
    (s2 : checkNonWTreeFin3 a d root p2 w2 = true)
    (s3 : checkNonWTreeFin3 a d root p3 w3 = true)
    (s4 : checkNonWTreeFin3 a d root p4 w4 = true)
    (s5 : checkNonWTreeFin3 a d root p5 w5 = true)
    (s6 : checkNonWTreeFin3 a d root p6 w6 = true)
    (s7 : checkNonWTreeFin3 a d root p7 w7 = true) :
    checkNonWTreeFin3 a d root
      (.node p (.node pL (.node pLL p0 p1) (.node pLR p2 p3))
               (.node pR (.node pRL p4 p5) (.node pRR p6 p7)))
      (.node w (.node wL (.node wLL w0 w1) (.node wLR w2 w3))
               (.node wR (.node wRL w4 w5) (.node wRR w6 w7))) = true :=
  checkNonWTreeFin3_node2 h0
    (checkNonWTreeFin3_node4 hL hLL hLR s0 s1 s2 s3)
    (checkNonWTreeFin3_node4 hR hRL hRR s4 s5 s6 s7)

end RunGameZ
