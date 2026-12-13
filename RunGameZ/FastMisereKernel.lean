/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.MaxLeanKernel

import Mathlib.Tactic

/-!
# Fast Pure-Kernel `P`-Only Misère Verifier (Primitive `Nat`/`Bool` Engine)

Accelerates pure-kernel `rfl` verification of `BlockGame` `P`-only certificates
without altering any definition or soundness theorem in `BlockGame.lean` or
`MaxLeanKernel.lean`:

- Replaces repeated unary kernel evaluations of `Nat.choose` inside `cap a d f g`
  with an `O(1)` table function `capFn : ℕ → ℕ → ℕ` proved pointwise equal to
  `cap a d` (`∀ f g, capFn f g = cap a d f g`).
- Eliminates `DecidableEq`/`ite`/`min`/`max`/`List.range`/`dedupList` overhead
  inside the hot kernel reducer, using only constructor matching and kernel-primitive
  `Nat.beq`, `Nat.ble`, `Nat.add`, `Nat.sub`, `Nat.div`, `Nat.mod`.
- Proves `checkPNodeMisereF_sound`, `pOnlyMisereF_loss`, and `pOnlyMisereF_win`,
  reducing directly to `MaxLeanKernel.pOnlyMisere_sound`.
-/

@[expose] public section

namespace RunGameZ

/-! ### 1. Kernel-Primitive `Nat` / `Bool` / `BlockPos` Helpers -/

def natMin (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => a | false => b

def natMax (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => b | false => a

private theorem natMin_eq (a b : ℕ) : natMin a b = min a b := by
  unfold natMin
  cases h : Nat.ble a b with
  | true =>
    have hle : a ≤ b := Nat.ble_eq.mp h
    simp [Nat.min_eq_left hle]
  | false =>
    have hgt : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    simp [Nat.min_eq_right (by omega : b ≤ a)]

private theorem natMax_eq (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  cases h : Nat.ble a b with
  | true =>
    have hle : a ≤ b := Nat.ble_eq.mp h
    simp [Nat.max_eq_right hle]
  | false =>
    have hgt : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    simp [Nat.max_eq_left (by omega : b ≤ a)]

def beqBS : BlockSize → BlockSize → Bool
  | .fin a, .fin b => Nat.beq a b
  | .lowInf, .lowInf => true
  | .highInf, .highInf => true
  | .bothInf, .bothInf => true
  | _, _ => false

private theorem beqBS_sound {s₁ s₂ : BlockSize} (h : beqBS s₁ s₂ = true) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [beqBS] at h ⊢
  exact h

def beqPos : BlockPos → BlockPos → Bool
  | [], [] => true
  | ((f₁, g₁), s₁) :: r₁, ((f₂, g₂), s₂) :: r₂ =>
    match Nat.beq f₁ f₂ with
    | true =>
      match Nat.beq g₁ g₂ with
      | true =>
        match beqBS s₁ s₂ with
        | true => beqPos r₁ r₂
        | false => false
      | false => false
    | false => false
  | _, _ => false

private theorem beqPos_sound : ∀ {p₁ p₂ : BlockPos}, beqPos p₁ p₂ = true → p₁ = p₂
  | [], [], _ => rfl
  | ((f₁, g₁), s₁) :: r₁, ((f₂, g₂), s₂) :: r₂, h => by
    unfold beqPos at h
    cases hf : Nat.beq f₁ f₂ with
    | false => simp [hf] at h
    | true =>
      cases hg : Nat.beq g₁ g₂ with
      | false => simp [hf, hg] at h
      | true =>
        cases hs : beqBS s₁ s₂ with
        | false => simp [hf, hg, hs] at h
        | true =>
          simp only [hf, hg, hs] at h
          have ef : f₁ = f₂ := beq_iff_eq.mp hf
          have eg : g₁ = g₂ := beq_iff_eq.mp hg
          have es : s₁ = s₂ := beqBS_sound hs
          have er : r₁ = r₂ := beqPos_sound h
          subst ef; subst eg; subst es; subst er; rfl

def capSizeF (c : ℕ) : BlockSize → Option BlockSize
  | .fin n =>
    match Nat.beq n 0 with
    | true => none
    | false =>
      match Nat.beq c 0 with
      | true => none
      | false => some (.fin (natMin n c))
  | .lowInf => match Nat.beq c 0 with | true => none | false => some .lowInf
  | .highInf => match Nat.beq c 0 with | true => none | false => some .highInf
  | .bothInf => match Nat.beq c 0 with | true => none | false => some .bothInf

private theorem capSizeF_eq (c : ℕ) (sz : BlockSize) : capSizeF c sz = capSize c sz := by
  cases sz with
  | fin n =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [capSizeF, capSize]
      have hnz : Nat.beq (m + 1) 0 = false := rfl
      rw [hnz]
      cases hc : Nat.beq c 0 with
      | true =>
        have hce : (c == 0) = true := hc
        simp [hce]
      | false =>
        have hce : (c == 0) = false := hc
        simp [hce, natMin_eq]
  | lowInf =>
    simp only [capSizeF, capSize]
    cases hc : Nat.beq c 0 with
    | true => have hce : (c == 0) = true := hc; simp [hce]
    | false => have hce : (c == 0) = false := hc; simp [hce]
  | highInf =>
    simp only [capSizeF, capSize]
    cases hc : Nat.beq c 0 with
    | true => have hce : (c == 0) = true := hc; simp [hce]
    | false => have hce : (c == 0) = false := hc; simp [hce]
  | bothInf =>
    simp only [capSizeF, capSize]
    cases hc : Nat.beq c 0 with
    | true => have hce : (c == 0) = true := hc; simp [hce]
    | false => have hce : (c == 0) = false := hc; simp [hce]

def addBlockSizeF (c : ℕ) : BlockSize → BlockSize → BlockSize
  | .fin n₁, .fin n₂ => .fin (natMin (Nat.add n₁ n₂) c)
  | .bothInf, _ => .bothInf
  | _, .bothInf => .bothInf
  | .lowInf, .highInf => .bothInf
  | .highInf, .lowInf => .bothInf
  | .lowInf, _ => .lowInf
  | _, .lowInf => .lowInf
  | .highInf, _ => .highInf
  | _, .highInf => .highInf

private theorem addBlockSizeF_eq (c : ℕ) (s₁ s₂ : BlockSize) :
    addBlockSizeF c s₁ s₂ = addBlockSize c s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp [addBlockSizeF, addBlockSize, natMin_eq]

def insertBlockGoF (c f g : ℕ) (sz' : BlockSize) : BlockPos → BlockPos
  | [] => [((f, g), sz')]
  | ((pf, pg), s) :: rest =>
    match Nat.beq pf f with
    | true =>
      match Nat.beq pg g with
      | true => ((pf, pg), addBlockSizeF c s sz') :: rest
      | false =>
        match Nat.ble (Nat.add pg 1) g with
        | true => ((f, g), sz') :: ((pf, pg), s) :: rest
        | false => ((pf, pg), s) :: insertBlockGoF c f g sz' rest
    | false =>
      match Nat.ble (Nat.add f 1) pf with
      | true => ((f, g), sz') :: ((pf, pg), s) :: rest
      | false => ((pf, pg), s) :: insertBlockGoF c f g sz' rest

private theorem insertBlockGoF_eq (c : ℕ) (fg : ℕ × ℕ) (sz' : BlockSize) :
    ∀ pos : BlockPos, insertBlockGoF c fg.1 fg.2 sz' pos = insertBlockGo c fg sz' pos
  | [] => rfl
  | ((pf, pg), s) :: rest => by
    rcases fg with ⟨f, g⟩
    unfold insertBlockGoF insertBlockGo
    dsimp only
    cases hf : Nat.beq pf f with
    | true =>
      have ef : pf = f := beq_iff_eq.mp hf
      subst ef
      cases hg : Nat.beq pg g with
      | true =>
        have eg : pg = g := beq_iff_eq.mp hg
        subst eg
        simp [addBlockSizeF_eq]
      | false =>
        have hne_g : pg ≠ g := fun heq => by subst heq; simp at hg
        have hne_p : ((pf, pg) == (pf, g)) = false := beq_false_of_ne (by simp [hne_g])
        simp only [hne_p, Bool.false_eq_true, ↓reduceIte, labelLt, lt_irrefl, decide_false,
          beq_self_eq_true, Bool.true_and, Bool.false_or]
        cases hlt : Nat.ble (Nat.add pg 1) g with
        | true =>
          have hpg : pg < g := by have := Nat.ble_eq.mp hlt; change pg + 1 ≤ g at this; omega
          simp [hpg]
        | false =>
          have hpg : ¬ pg < g := fun h => by
            have : Nat.ble (Nat.add pg 1) g = true := Nat.ble_eq.mpr (by change pg + 1 ≤ g; omega)
            rw [this] at hlt; cases hlt
          simp [hpg, insertBlockGoF_eq c (pf, g) sz' rest]
    | false =>
      have hne_f : pf ≠ f := fun heq => by subst heq; simp at hf
      have hne_p : ((pf, pg) == (f, g)) = false := beq_false_of_ne (by simp [hne_f])
      have hne_fe : (f == pf) = false := beq_false_of_ne (Ne.symm hne_f)
      simp only [hne_p, Bool.false_eq_true, ↓reduceIte, labelLt, hne_fe, Bool.false_and,
        Bool.or_false]
      cases hlt : Nat.ble (Nat.add f 1) pf with
      | true =>
        have hfp : f < pf := by have := Nat.ble_eq.mp hlt; change f + 1 ≤ pf at this; omega
        simp [hfp]
      | false =>
        have hfp : ¬ f < pf := fun h => by
          have : Nat.ble (Nat.add f 1) pf = true := Nat.ble_eq.mpr (by change f + 1 ≤ pf; omega)
          rw [this] at hlt; cases hlt
        simp [hfp, insertBlockGoF_eq c (f, g) sz' rest]

def insertBlockF (capFn : ℕ → ℕ → ℕ) (f g : ℕ) (sz : BlockSize) (pos : BlockPos) : BlockPos :=
  let c := capFn f g
  match capSizeF c sz with
  | none => pos
  | some sz' => insertBlockGoF c f g sz' pos

theorem insertBlockF_eq {a d : ℕ} {capFn : ℕ → ℕ → ℕ} (hcap : ∀ f g, capFn f g = cap a d f g)
    (fg : ℕ × ℕ) (sz : BlockSize) (pos : BlockPos) :
    insertBlockF capFn fg.1 fg.2 sz pos = insertBlock a d fg sz pos := by
  unfold insertBlockF insertBlock
  dsimp only
  rw [hcap, capSizeF_eq]
  cases capSize (cap a d fg.1 fg.2) sz with
  | none => rfl
  | some sz' => exact insertBlockGoF_eq _ fg sz' pos

def stepBlockGoF (capFn : ℕ → ℕ → ℕ) (f g f1 g1 : ℕ) (bl ab : BlockSize) :
    BlockPos → BlockPos → BlockPos
  | acc, [] => acc
  | acc, ((pf, pg), s) :: rest =>
    let acc' :=
      match Nat.beq pf f with
      | true =>
        match Nat.beq pg g with
        | true => insertBlockF capFn f1 g ab (insertBlockF capFn f g1 bl acc)
        | false =>
          match Nat.ble g pg with
          | true => insertBlockF capFn pf (natMax pg g1) s acc
          | false => insertBlockF capFn (natMax pf f1) pg s acc
      | false =>
        match Nat.ble pf f with
        | true =>
          match Nat.ble g pg with
          | true => insertBlockF capFn pf (natMax pg g1) s acc
          | false => insertBlockF capFn (natMax pf f1) pg s acc
        | false => insertBlockF capFn (natMax pf f1) pg s acc
    stepBlockGoF capFn f g f1 g1 bl ab acc' rest

def stepBlockF (capFn : ℕ → ℕ → ℕ) (pos : BlockPos) (fg : ℕ × ℕ) (bl ab : BlockSize) : BlockPos :=
  stepBlockGoF capFn fg.1 fg.2 (Nat.add fg.1 1) (Nat.add fg.2 1) bl ab [] pos

private theorem stepBlockGoF_eq {a d : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hcap : ∀ f g, capFn f g = cap a d f g) (f g : ℕ) (bl ab : BlockSize) :
    ∀ (acc rest : BlockPos),
      stepBlockGoF capFn f g (Nat.add f 1) (Nat.add g 1) bl ab acc rest =
      rest.foldl (fun acc entry =>
        let p := entry.1
        let s := entry.2
        if p == (f, g) then
          insertBlock a d (f + 1, g) ab (insertBlock a d (f, g + 1) bl acc)
        else if p.1 ≤ f && g ≤ p.2 then
          insertBlock a d (p.1, max p.2 (g + 1)) s acc
        else
          insertBlock a d (max p.1 (f + 1), p.2) s acc) acc
  | acc, [] => rfl
  | acc, ((pf, pg), s) :: rest => by
    unfold stepBlockGoF
    simp only [List.foldl_cons]
    rw [stepBlockGoF_eq hcap f g bl ab _ rest]
    congr 1
    cases hf : Nat.beq pf f with
    | true =>
      have ef : pf = f := beq_iff_eq.mp hf
      subst ef
      cases hg : Nat.beq pg g with
      | true =>
        have eg : pg = g := beq_iff_eq.mp hg
        subst eg
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [insertBlockF_eq hcap (pf, pg + 1) bl acc,
            insertBlockF_eq hcap (pf + 1, pg) ab _]
      | false =>
        have hne_g : pg ≠ g := fun heq => by subst heq; simp at hg
        have hne_p : ((pf, pg) == (pf, g)) = false := beq_false_of_ne (by simp [hne_g])
        simp only [hne_p, Bool.false_eq_true, ↓reduceIte, le_refl, decide_true, Bool.true_and]
        cases hbg : Nat.ble g pg with
        | true =>
          have hle : g ≤ pg := Nat.ble_eq.mp hbg
          simp only [hle, decide_true, ↓reduceIte]
          rw [natMax_eq, insertBlockF_eq hcap (pf, max pg (g + 1)) s acc]
        | false =>
          have hgt : ¬ g ≤ pg := fun h => by rw [Nat.ble_eq.mpr h] at hbg; cases hbg
          simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [natMax_eq, insertBlockF_eq hcap (max pf (pf + 1), pg) s acc]
    | false =>
      have hne_f : pf ≠ f := fun heq => by subst heq; simp at hf
      have hne_p : ((pf, pg) == (f, g)) = false := beq_false_of_ne (by simp [hne_f])
      simp only [hne_p, Bool.false_eq_true, ↓reduceIte]
      cases hbf : Nat.ble pf f with
      | true =>
        have hlef : pf ≤ f := Nat.ble_eq.mp hbf
        simp only [hlef, decide_true, Bool.true_and]
        cases hbg : Nat.ble g pg with
        | true =>
          have hleg : g ≤ pg := Nat.ble_eq.mp hbg
          simp only [hleg, decide_true, ↓reduceIte]
          rw [natMax_eq, insertBlockF_eq hcap (pf, max pg (g + 1)) s acc]
        | false =>
          have hgtg : ¬ g ≤ pg := fun h => by rw [Nat.ble_eq.mpr h] at hbg; cases hbg
          simp only [hgtg, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [natMax_eq, insertBlockF_eq hcap (max pf (f + 1), pg) s acc]
      | false =>
        have hgtf : ¬ pf ≤ f := fun h => by rw [Nat.ble_eq.mpr h] at hbf; cases hbf
        simp only [hgtf, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [natMax_eq, insertBlockF_eq hcap (max pf (f + 1), pg) s acc]

theorem stepBlockF_eq {a d : ℕ} {capFn : ℕ → ℕ → ℕ} (hcap : ∀ f g, capFn f g = cap a d f g)
    (pos : BlockPos) (fg : ℕ × ℕ) (bl ab : BlockSize) :
    stepBlockF capFn pos fg bl ab = stepBlock a d pos fg bl ab := by
  rcases fg with ⟨f, g⟩
  exact stepBlockGoF_eq hcap f g bl ab [] pos

def lookupBlockF (f g : ℕ) : BlockPos → Option BlockSize
  | [] => none
  | ((pf, pg), sz) :: rest =>
    match Nat.beq pf f with
    | true =>
      match Nat.beq pg g with
      | true => some sz
      | false => lookupBlockF f g rest
    | false => lookupBlockF f g rest

private theorem lookupBlockF_eq (fg : ℕ × ℕ) :
    ∀ pos : BlockPos, lookupBlockF fg.1 fg.2 pos = lookupBlock pos fg
  | [] => rfl
  | ((pf, pg), sz) :: rest => by
    rcases fg with ⟨f, g⟩
    unfold lookupBlockF lookupBlock
    dsimp only
    cases hf : Nat.beq pf f with
    | true =>
      have ef : pf = f := beq_iff_eq.mp hf
      subst ef
      cases hg : Nat.beq pg g with
      | true =>
        have eg : pg = g := beq_iff_eq.mp hg
        subst eg; simp
      | false =>
        have hne : pg ≠ g := fun heq => by subst heq; simp at hg
        have hne_p : ((pf, pg) == (pf, g)) = false := beq_false_of_ne (by simp [hne])
        simp [hne_p, lookupBlockF_eq (pf, g) rest]
    | false =>
      have hne : pf ≠ f := fun heq => by subst heq; simp at hf
      have hne_p : ((pf, pg) == (f, g)) = false := beq_false_of_ne (by simp [hne])
      simp [hne_p, lookupBlockF_eq (f, g) rest]

def binGetF : BinTree BlockPos → ℕ → Option BlockPos
  | .empty, _ => none
  | .node val left right, idx =>
    match Nat.beq idx 0 with
    | true => some val
    | false =>
      let n := Nat.sub idx 1
      match Nat.beq (Nat.mod n 2) 0 with
      | true => binGetF left (Nat.div n 2)
      | false => binGetF right (Nat.div n 2)

private theorem binGetF_eq : ∀ (t : BinTree BlockPos) (idx : ℕ), binGetF t idx = t.get? idx
  | .empty, _ => rfl
  | .node val left right, 0 => rfl
  | .node val left right, n + 1 => by
    simp only [binGetF, BinTree.get?]
    have hnz : Nat.beq (n + 1) 0 = false := rfl
    have hsub : Nat.sub (n + 1) 1 = n := Nat.add_sub_cancel n 1
    rw [hnz, hsub]
    dsimp only
    cases hm : Nat.beq (Nat.mod n 2) 0 with
    | true =>
      have hme : (n % 2 == 0) = true := hm
      simp only [hme, ↓reduceIte]
      exact binGetF_eq left (n / 2)
    | false =>
      have hme : (n % 2 == 0) = false := hm
      simp only [hme, Bool.false_eq_true, ↓reduceIte]
      exact binGetF_eq right (n / 2)

def decodeSizeF (c : ℕ) : BlockSize :=
  match Nat.beq c 509 with
  | true => .lowInf
  | false =>
    match Nat.beq c 510 with
    | true => .highInf
    | false =>
      match Nat.beq c 511 with
      | true => .bothInf
      | false => .fin c

private theorem decodeSizeF_eq (c : ℕ) : decodeSizeF c = decodeSize c := by
  unfold decodeSizeF decodeSize
  cases h1 : Nat.beq c 509 with
  | true => have e1 : (c == 509) = true := h1; simp [e1]
  | false =>
    have e1 : (c == 509) = false := h1
    cases h2 : Nat.beq c 510 with
    | true => have e2 : (c == 510) = true := h2; simp [e1, e2]
    | false =>
      have e2 : (c == 510) = false := h2
      cases h3 : Nat.beq c 511 with
      | true => have e3 : (c == 511) = true := h3; simp [e1, e2, e3]
      | false => have e3 : (c == 511) = false := h3; simp [e1, e2, e3]

/-! ### 2. `O(1)` Split Validity Predicate & Fast Reply Checker -/

/-- `O(1)` arithmetic check for `(bl, ab) ∈ splits cL cR sz` using kernel-primitive `Nat.ble`/`Nat.beq`. -/
def isValidSplit (cL cR : ℕ) : BlockSize → BlockSize → BlockSize → Bool
  | .bothInf, .lowInf, .highInf => true
  | .lowInf, .lowInf, .fin k => Nat.ble k cR
  | .highInf, .fin k, .highInf => Nat.ble k cL
  | .fin s, .fin b, .fin a =>
    match Nat.ble b cL with
    | true =>
      match Nat.ble a cR with
      | true =>
        let sum := Nat.add (Nat.add b a) 1
        match Nat.ble sum s with
        | true =>
          match Nat.beq b cL with
          | true => true
          | false =>
            match Nat.beq a cR with
            | true => true
            | false => Nat.beq sum s
        | false => false
      | false => false
    | false => false
  | _, _, _ => false

theorem isValidSplit_sound {cL cR : ℕ} {sz bl ab : BlockSize}
    (h : isValidSplit cL cR sz bl ab = true) :
    (bl, ab) ∈ splits cL cR sz := by
  cases sz with
  | bothInf =>
    cases bl <;> cases ab <;> simp [isValidSplit, splits] at h ⊢
  | lowInf =>
    cases bl <;> cases ab <;> simp [isValidSplit, Nat.ble_eq] at h
    rename_i k
    simp only [splits, List.mem_map, List.mem_range, Prod.mk.injEq, true_and]
    exact ⟨k, by omega, rfl⟩
  | highInf =>
    cases bl <;> cases ab <;> simp [isValidSplit, Nat.ble_eq] at h
    rename_i k
    simp only [splits, List.mem_map, List.mem_range, Prod.mk.injEq, and_true]
    exact ⟨k, by omega, rfl⟩
  | fin s =>
    cases bl with
    | lowInf => simp [isValidSplit] at h
    | highInf => simp [isValidSplit] at h
    | bothInf => simp [isValidSplit] at h
    | fin b =>
      cases ab with
      | lowInf => simp [isValidSplit] at h
      | highInf => simp [isValidSplit] at h
      | bothInf => simp [isValidSplit] at h
      | fin a =>
        simp only [isValidSplit] at h
        cases hb : Nat.ble b cL with
        | false => simp [hb] at h
        | true =>
          cases ha : Nat.ble a cR with
          | false => simp [hb, ha] at h
          | true =>
            cases hsum : ((b.add a).add 1).ble s with
            | false => simp only [hb, ha, hsum] at h; cases h
            | true =>
              have hbL : b ≤ cL := Nat.ble_eq.mp hb
              have haR : a ≤ cR := Nat.ble_eq.mp ha
              have hba : b + a + 1 ≤ s := Nat.ble_eq.mp hsum
              simp only [splits, List.mem_map, List.mem_range, Prod.mk.injEq, BlockSize.fin.injEq]
              by_cases hlt : b < cL
              · refine ⟨b, by omega, by omega, ?_⟩
                have hbe : Nat.beq b cL = false := by
                  change (b == cL) = false
                  exact beq_false_of_ne (by omega : b ≠ cL)
                simp only [hb, ha, hsum, hbe] at h
                cases hae : Nat.beq a cR with
                | true => have : a = cR := beq_iff_eq.mp hae; omega
                | false =>
                  simp only [hae] at h
                  have heq : b + a + 1 = s := beq_iff_eq.mp h
                  omega
              · refine ⟨s - 1 - a, by omega, by omega, by omega⟩

/-- Fast reply checker using `capFn`, primitive arithmetic, and `beqPos`. -/
def checkMisereReplyF (capFn : ℕ → ℕ → ℕ) (pTable : BinTree BlockPos) (q : BlockPos) (w : ℕ) : Bool :=
  let ab := decodeSizeF (Nat.mod w 512)
  let w1 := Nat.div w 512
  let bl := decodeSizeF (Nat.mod w1 512)
  let w2 := Nat.div w1 512
  let g := Nat.mod w2 16
  let w3 := Nat.div w2 16
  let f := Nat.mod w3 16
  let targetP := Nat.div w3 16
  match lookupBlockF f g q with
  | none => false
  | some sz =>
    let f1 := Nat.add f 1
    let g1 := Nat.add g 1
    match isValidSplit (capFn f g1) (capFn f1 g) sz bl ab with
    | false => false
    | true =>
      match binGetF pTable targetP with
      | none => false
      | some ppos => beqPos (stepBlockGoF capFn f g f1 g1 bl ab [] q) ppos

theorem checkMisereReplyF_sound {a d : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hcap : ∀ f g, capFn f g = cap a d f g)
    {pTable : BinTree BlockPos} {q : BlockPos} {w : ℕ}
    (h : checkMisereReplyF capFn pTable q w = true) :
    checkMisereReply a d pTable q w = true := by
  unfold checkMisereReplyF at h
  unfold checkMisereReply decodeMove
  dsimp only at h ⊢
  rw [decodeSizeF_eq, decodeSizeF_eq] at h
  set ab := decodeSize (w % 512)
  set bl := decodeSize ((w / 512) % 512)
  set g := ((w / 512) / 512) % 16
  set f := (((w / 512) / 512) / 16) % 16
  set targetP := (((w / 512) / 512) / 16) / 16
  change (match lookupBlockF f g q with
    | none => false
    | some sz =>
      match isValidSplit (capFn f (g + 1)) (capFn (f + 1) g) sz bl ab with
      | false => false
      | true =>
        match binGetF pTable targetP with
        | none => false
        | some ppos =>
          beqPos (stepBlockGoF capFn f g (Nat.add f 1) (Nat.add g 1) bl ab [] q) ppos) = true at h
  rw [lookupBlockF_eq (f, g) q] at h
  cases hlook : lookupBlock q (f, g) with
  | none => simp [hlook] at h
  | some sz =>
    simp only [hlook] at h ⊢
    cases hsp : isValidSplit (capFn f (g + 1)) (capFn (f + 1) g) sz bl ab with
    | false => simp [hsp] at h
    | true =>
      simp only [hsp] at h
      cases hget : binGetF pTable targetP with
      | none => simp [hget] at h
      | some ppos =>
        simp only [hget] at h
        have hget' : pTable.get? targetP = some ppos := by rwa [binGetF_eq] at hget
        have hstep_eq : stepBlockGoF capFn f g (Nat.add f 1) (Nat.add g 1) bl ab [] q = ppos :=
          beqPos_sound h
        have hstep_a : stepBlock a d q (f, g) bl ab = ppos := by
          rw [← stepBlockF_eq hcap q (f, g) bl ab]
          exact hstep_eq
        have hsp_mem : (bl, ab) ∈ splits (cap a d f (g + 1)) (cap a d (f + 1) g) sz := by
          have hs := isValidSplit_sound hsp
          rwa [hcap, hcap] at hs
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, hget', beq_iff_eq]
        exact ⟨hsp_mem, hstep_a⟩

/-! ### 3. Zero-Allocation Direct-Fold `P`-Node & Sharded Tree Checker -/

def checkFinSplitsF (capFn : ℕ → ℕ → ℕ) (pTable : BinTree BlockPos) (pos : BlockPos)
    (f g f1 g1 cL cR : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, ws => some ws
  | k + 1, i, w :: ws =>
    let q := stepBlockGoF capFn f g f1 g1 (.fin (natMin i cL)) (.fin (natMin k cR)) [] pos
    match checkMisereReplyF capFn pTable q w with
    | true => checkFinSplitsF capFn pTable pos f g f1 g1 cL cR k (Nat.add i 1) ws
    | false => none
  | _ + 1, _, [] => none

def checkLowSplitsF (capFn : ℕ → ℕ → ℕ) (pTable : BinTree BlockPos) (pos : BlockPos)
    (f g f1 g1 : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, ws => some ws
  | rem + 1, k, w :: ws =>
    let q := stepBlockGoF capFn f g f1 g1 .lowInf (.fin k) [] pos
    match checkMisereReplyF capFn pTable q w with
    | true => checkLowSplitsF capFn pTable pos f g f1 g1 rem (Nat.add k 1) ws
    | false => none
  | _ + 1, _, [] => none

def checkHighSplitsF (capFn : ℕ → ℕ → ℕ) (pTable : BinTree BlockPos) (pos : BlockPos)
    (f g f1 g1 : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, ws => some ws
  | rem + 1, k, w :: ws =>
    let q := stepBlockGoF capFn f g f1 g1 (.fin k) .highInf [] pos
    match checkMisereReplyF capFn pTable q w with
    | true => checkHighSplitsF capFn pTable pos f g f1 g1 rem (Nat.add k 1) ws
    | false => none
  | _ + 1, _, [] => none

def checkBlocksF (capFn : ℕ → ℕ → ℕ) (pTable : BinTree BlockPos) (pos : BlockPos) :
    BlockPos → List ℕ → Bool
  | [], [] => true
  | ((f, g), sz) :: rest, ws =>
    let f1 := Nat.add f 1
    let g1 := Nat.add g 1
    let next? := match sz with
      | .bothInf =>
        match ws with
        | w :: ws' =>
          match checkMisereReplyF capFn pTable
              (stepBlockGoF capFn f g f1 g1 .lowInf .highInf [] pos) w with
          | true => some ws'
          | false => none
        | [] => none
      | .lowInf =>
        checkLowSplitsF capFn pTable pos f g f1 g1 (Nat.add (capFn f1 g) 1) 0 ws
      | .highInf =>
        checkHighSplitsF capFn pTable pos f g f1 g1 (Nat.add (capFn f g1) 1) 0 ws
      | .fin s =>
        checkFinSplitsF capFn pTable pos f g f1 g1 (capFn f g1) (capFn f1 g) s 0 ws
    match next? with
    | some ws' => checkBlocksF capFn pTable pos rest ws'
    | none => false
  | _, _ => false

/-- Fast single P-node check over raw splits without `dedupList` or intermediate list allocation. -/
def checkPNodeMisereF (capFn : ℕ → ℕ → ℕ) (pTable : BinTree BlockPos) (pos : BlockPos)
    (ws : List ℕ) : Bool :=
  checkBlocksF capFn pTable pos pos ws

/-- Fast sharded `BinTree` checker using `checkPNodeMisereF`. -/
def checkPTreeMisereF (capFn : ℕ → ℕ → ℕ) (rootTable : BinTree BlockPos) :
    BinTree BlockPos → BinTree (List ℕ) → Bool
  | .empty, .empty => true
  | .node pos pl pr, .node ws wl wr =>
    match checkPNodeMisereF capFn rootTable pos ws with
    | false => false
    | true =>
      match checkPTreeMisereF capFn rootTable pl wl with
      | false => false
      | true => checkPTreeMisereF capFn rootTable pr wr
  | _, _ => false

private theorem checkFinSplitsF_sound {a d : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hcap : ∀ f g, capFn f g = cap a d f g)
    {pTable : BinTree BlockPos} {pos : BlockPos} {f g cL cR : ℕ} :
    ∀ (rem i : ℕ) (ws ws' : List ℕ),
      checkFinSplitsF capFn pTable pos f g (Nat.add f 1) (Nat.add g 1) cL cR rem i ws = some ws' →
      ∀ j, i ≤ j → j < i + rem →
        ∃ w, checkMisereReply a d pTable
          (stepBlock a d pos (f, g) (.fin (min j cL)) (.fin (min (i + rem - 1 - j) cR))) w = true
  | 0, _, _, _, _, j, hij, hlt => by omega
  | k + 1, i, [], _, h, _, _, _ => by simp [checkFinSplitsF] at h
  | k + 1, i, w :: ws, ws', h, j, hij, hlt => by
    unfold checkFinSplitsF at h
    dsimp only at h
    cases hr : checkMisereReplyF capFn pTable
        (stepBlockGoF capFn f g (Nat.add f 1) (Nat.add g 1)
          (.fin (natMin i cL)) (.fin (natMin k cR)) [] pos) w with
    | false => simp [hr] at h
    | true =>
      simp only [hr] at h
      by_cases hji : j = i
      · subst hji
        refine ⟨w, ?_⟩
        have hstep : stepBlockGoF capFn f g (Nat.add f 1) (Nat.add g 1)
            (.fin (natMin j cL)) (.fin (natMin k cR)) [] pos =
            stepBlock a d pos (f, g) (.fin (min j cL)) (.fin (min (j + (k + 1) - 1 - j) cR)) := by
          rw [natMin_eq, natMin_eq, (by omega : j + (k + 1) - 1 - j = k)]
          exact stepBlockF_eq hcap pos (f, g) _ _
        rw [hstep] at hr
        exact checkMisereReplyF_sound hcap hr
      · have hih := checkFinSplitsF_sound hcap k (Nat.add i 1) ws ws' h j (by change i + 1 ≤ j; omega) (by change j < (i + 1) + k; omega)
        have heq : (Nat.add i 1) + k - 1 - j = i + (k + 1) - 1 - j := by change (i + 1) + k - 1 - j = _; omega
        rwa [heq] at hih

private theorem checkLowSplitsF_sound {a d : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hcap : ∀ f g, capFn f g = cap a d f g)
    {pTable : BinTree BlockPos} {pos : BlockPos} {f g : ℕ} :
    ∀ (rem k : ℕ) (ws ws' : List ℕ),
      checkLowSplitsF capFn pTable pos f g (Nat.add f 1) (Nat.add g 1) rem k ws = some ws' →
      ∀ j, k ≤ j → j < k + rem →
        ∃ w, checkMisereReply a d pTable (stepBlock a d pos (f, g) .lowInf (.fin j)) w = true
  | 0, _, _, _, _, j, hkj, hlt => by omega
  | rem + 1, k, [], _, h, _, _, _ => by simp [checkLowSplitsF] at h
  | rem + 1, k, w :: ws, ws', h, j, hkj, hlt => by
    unfold checkLowSplitsF at h
    dsimp only at h
    cases hr : checkMisereReplyF capFn pTable
        (stepBlockGoF capFn f g (Nat.add f 1) (Nat.add g 1) .lowInf (.fin k) [] pos) w with
    | false => simp [hr] at h
    | true =>
      simp only [hr] at h
      by_cases hjk : j = k
      · subst hjk
        refine ⟨w, ?_⟩
        have hstep : stepBlockGoF capFn f g (Nat.add f 1) (Nat.add g 1) .lowInf (.fin j) [] pos =
            stepBlock a d pos (f, g) .lowInf (.fin j) :=
          stepBlockF_eq hcap pos (f, g) .lowInf (.fin j)
        rw [hstep] at hr
        exact checkMisereReplyF_sound hcap hr
      · exact checkLowSplitsF_sound hcap rem (Nat.add k 1) ws ws' h j
          (by change k + 1 ≤ j; omega) (by change j < (k + 1) + rem; omega)

private theorem checkHighSplitsF_sound {a d : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hcap : ∀ f g, capFn f g = cap a d f g)
    {pTable : BinTree BlockPos} {pos : BlockPos} {f g : ℕ} :
    ∀ (rem k : ℕ) (ws ws' : List ℕ),
      checkHighSplitsF capFn pTable pos f g (Nat.add f 1) (Nat.add g 1) rem k ws = some ws' →
      ∀ j, k ≤ j → j < k + rem →
        ∃ w, checkMisereReply a d pTable (stepBlock a d pos (f, g) (.fin j) .highInf) w = true
  | 0, _, _, _, _, j, hkj, hlt => by omega
  | rem + 1, k, [], _, h, _, _, _ => by simp [checkHighSplitsF] at h
  | rem + 1, k, w :: ws, ws', h, j, hkj, hlt => by
    unfold checkHighSplitsF at h
    dsimp only at h
    cases hr : checkMisereReplyF capFn pTable
        (stepBlockGoF capFn f g (Nat.add f 1) (Nat.add g 1) (.fin k) .highInf [] pos) w with
    | false => simp [hr] at h
    | true =>
      simp only [hr] at h
      by_cases hjk : j = k
      · subst hjk
        refine ⟨w, ?_⟩
        have hstep : stepBlockGoF capFn f g (Nat.add f 1) (Nat.add g 1) (.fin j) .highInf [] pos =
            stepBlock a d pos (f, g) (.fin j) .highInf :=
          stepBlockF_eq hcap pos (f, g) (.fin j) .highInf
        rw [hstep] at hr
        exact checkMisereReplyF_sound hcap hr
      · exact checkHighSplitsF_sound hcap rem (Nat.add k 1) ws ws' h j
          (by change k + 1 ≤ j; omega) (by change j < (k + 1) + rem; omega)

private theorem checkBlocksF_sound {a d : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hcap : ∀ f g, capFn f g = cap a d f g)
    {pTable : BinTree BlockPos} {pos : BlockPos} :
    ∀ (blocks : BlockPos) (ws : List ℕ),
      checkBlocksF capFn pTable pos blocks ws = true →
      ∀ fg sz, (fg, sz) ∈ blocks →
        ∀ bl ab, (bl, ab) ∈ splits (cap a d fg.1 (fg.2 + 1)) (cap a d (fg.1 + 1) fg.2) sz →
          ∃ w, checkMisereReply a d pTable (stepBlock a d pos fg bl ab) w = true
  | [], _, _, _, _, hmem, _, _, _ => by simp at hmem
  | ((f, g), sz) :: rest, ws, h, fg, sz', hmem, bl, ab, hsp => by
    unfold checkBlocksF at h
    dsimp only at h
    cases hnext : (match sz with
      | .bothInf =>
        match ws with
        | w :: ws' =>
          match checkMisereReplyF capFn pTable
              (stepBlockGoF capFn f g (Nat.add f 1) (Nat.add g 1) .lowInf .highInf [] pos) w with
          | true => some ws'
          | false => none
        | [] => none
      | .lowInf =>
        checkLowSplitsF capFn pTable pos f g (Nat.add f 1) (Nat.add g 1) (Nat.add (capFn (Nat.add f 1) g) 1) 0 ws
      | .highInf =>
        checkHighSplitsF capFn pTable pos f g (Nat.add f 1) (Nat.add g 1) (Nat.add (capFn f (Nat.add g 1)) 1) 0 ws
      | .fin s =>
        checkFinSplitsF capFn pTable pos f g (Nat.add f 1) (Nat.add g 1) (capFn f (Nat.add g 1)) (capFn (Nat.add f 1) g) s 0 ws) with
    | none => simp [hnext] at h
    | some ws' =>
      simp only [hnext] at h
      simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hrest
      · cases sz' with
        | bothInf =>
          cases ws with
          | nil => simp at hnext
          | cons w wt =>
            dsimp only at hnext
            cases hr : checkMisereReplyF capFn pTable
                (stepBlockGoF capFn f g (Nat.add f 1) (Nat.add g 1) .lowInf .highInf [] pos) w with
            | false => simp [hr] at hnext
            | true =>
              simp only [splits, List.mem_singleton, Prod.mk.injEq] at hsp
              rcases hsp with ⟨rfl, rfl⟩
              refine ⟨w, ?_⟩
              have hstep := stepBlockF_eq hcap pos (f, g) .lowInf .highInf
              rw [stepBlockF] at hstep
              dsimp only at hstep
              rw [hstep] at hr
              exact checkMisereReplyF_sound hcap hr
        | lowInf =>
          dsimp only at hnext
          simp only [splits, List.mem_map, List.mem_range, Prod.mk.injEq] at hsp
          rcases hsp with ⟨k, hk, rfl, rfl⟩
          have hk' : k < 0 + Nat.add (capFn (Nat.add f 1) g) 1 := by
            rw [Nat.zero_add]
            have hc := hcap (f + 1) g
            change k < capFn (f + 1) g + 1
            omega
          exact checkLowSplitsF_sound hcap _ 0 ws ws' hnext k (Nat.zero_le k) hk'
        | highInf =>
          dsimp only at hnext
          simp only [splits, List.mem_map, List.mem_range, Prod.mk.injEq] at hsp
          rcases hsp with ⟨k, hk, rfl, rfl⟩
          have hk' : k < 0 + Nat.add (capFn f (Nat.add g 1)) 1 := by
            rw [Nat.zero_add]
            have hc := hcap f (g + 1)
            change k < capFn f (g + 1) + 1
            omega
          exact checkHighSplitsF_sound hcap _ 0 ws ws' hnext k (Nat.zero_le k) hk'
        | fin s =>
          dsimp only at hnext
          simp only [splits, List.mem_map, List.mem_range, Prod.mk.injEq] at hsp
          rcases hsp with ⟨i, hi, rfl, rfl⟩
          have hfin := checkFinSplitsF_sound hcap s 0 ws ws' hnext i (Nat.zero_le i) (by omega)
          have hcL : capFn f (Nat.add g 1) = cap a d f (g + 1) := hcap f (g + 1)
          have hcR : capFn (Nat.add f 1) g = cap a d (f + 1) g := hcap (f + 1) g
          have hs_eq : 0 + s - 1 - i = s - 1 - i := by omega
          rw [hcL, hcR, hs_eq] at hfin
          exact hfin
      · exact checkBlocksF_sound hcap rest ws' h fg sz' hrest bl ab hsp

private theorem mem_dedupGo_subset {β : Type*} [BEq β] {x : β} :
    ∀ (seen xs : List β), x ∈ dedupGo seen xs → x ∈ seen ∨ x ∈ xs
  | seen, [], h => Or.inl (by simpa [dedupGo] using h)
  | seen, y :: ys, h => by
    simp only [dedupGo] at h
    split_ifs at h with hcont
    · rcases mem_dedupGo_subset seen ys h with hs | hys
      · exact Or.inl hs
      · exact Or.inr (List.mem_cons_of_mem y hys)
    · rcases mem_dedupGo_subset (y :: seen) ys h with hs | hys
      · simp only [List.mem_cons] at hs
        rcases hs with rfl | hseen
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hseen
      · exact Or.inr (List.mem_cons_of_mem y hys)

private theorem mem_dedupList_subset {β : Type*} [BEq β] {x : β} {xs : List β}
    (hx : x ∈ dedupList xs) : x ∈ xs :=
  (mem_dedupGo_subset [] xs hx).resolve_left (by simp)

private theorem exists_checkMisereReplies {a d : ℕ} {pTable : BinTree BlockPos} :
    ∀ qs : List BlockPos,
      (∀ q ∈ qs, ∃ w, checkMisereReply a d pTable q w = true) →
      ∃ ws, checkMisereReplies a d pTable qs ws = true
  | [], _ => ⟨[], rfl⟩
  | q :: qs, hall => by
    obtain ⟨w, hw⟩ := hall q List.mem_cons_self
    obtain ⟨ws, hws⟩ := exists_checkMisereReplies qs (fun q' hq' => hall q' (List.mem_cons_of_mem q hq'))
    exact ⟨w :: ws, by simp [checkMisereReplies, hw, hws]⟩

theorem checkPNodeMisereF_sound {a d : ℕ} {capFn : ℕ → ℕ → ℕ}
    (hcap : ∀ f g, capFn f g = cap a d f g)
    {pTable : BinTree BlockPos} {pos : BlockPos} {ws : List ℕ}
    (h : checkPNodeMisereF capFn pTable pos ws = true) :
    ∃ ws', checkPNodeMisere a d pTable pos ws' = true := by
  unfold checkPNodeMisere
  apply exists_checkMisereReplies
  intro q hq
  have hmem := mem_dedupList_subset hq
  simp only [allBlockMoves, List.mem_flatMap, List.mem_map] at hmem
  rcases hmem with ⟨⟨fg, sz⟩, hblk, ⟨bl, ab⟩, hsp, rfl⟩
  exact checkBlocksF_sound hcap pos ws h fg sz hblk bl ab hsp

theorem checkPTreeMisereF_get? {capFn : ℕ → ℕ → ℕ} {rootTable t : BinTree BlockPos}
    {wt : BinTree (List ℕ)} (h : checkPTreeMisereF capFn rootTable t wt = true) :
    ∀ {i : ℕ} {pos : BlockPos}, t.get? i = some pos →
      ∃ ws : List ℕ, checkPNodeMisereF capFn rootTable pos ws = true := by
  induction t generalizing wt with
  | empty => intro i pos hget; simp [BinTree.get?] at hget
  | node p pl pr ihl ihr =>
    cases wt with
    | empty => simp [checkPTreeMisereF] at h
    | node ws wl wr =>
      unfold checkPTreeMisereF at h
      cases hp : checkPNodeMisereF capFn rootTable p ws with
      | false => simp [hp] at h
      | true =>
        simp only [hp] at h
        cases hl : checkPTreeMisereF capFn rootTable pl wl with
        | false => simp [hl] at h
        | true =>
          simp only [hl] at h
          intro i pos hget
          cases i with
          | zero =>
            simp only [BinTree.get?, Option.some.injEq] at hget
            subst hget; exact ⟨ws, hp⟩
          | succ n =>
            simp only [BinTree.get?] at hget
            split_ifs at hget
            · exact ihl hl hget
            · exact ihr h hget

/-- Prove `MisereLoss a d r` directly from a verified `checkPTreeMisereF` certificate. -/
theorem pOnlyMisereF_loss {α : Type*} [LinearOrder α] [LocallyFiniteOrder α] [Nonempty α]
    {a d : ℕ} {capFn : ℕ → ℕ → ℕ} (hcap : ∀ f g, capFn f g = cap a d f g)
    (ha : 1 ≤ a) (hd : 1 ≤ d) {pTable : BinTree BlockPos}
    {wTree : BinTree (List ℕ)} (hcert : checkPTreeMisereF capFn pTable pTable wTree = true)
    {r : List α} (hnd : r.Nodup) (hnt : ¬ IsTerminal a d r)
    {idx : ℕ} {pos : BlockPos} (hget : pTable.get? idx = some pos) (hm : Matches a d r pos) :
    MisereLoss a d r :=
  pOnlyMisere_sound ha hd
    (fun _ _ hg =>
      let ⟨_, hw⟩ := checkPTreeMisereF_get? hcert hg
      checkPNodeMisereF_sound hcap hw)
    ((a - 1) * (d - 1) + 1 - r.length) r hnd hnt le_rfl idx pos hget hm

/-- Prove `MisereWin a d r` directly from a verified `checkPTreeMisereF` certificate plus ONE
packed winning opening move `w` from `rootPos` into `pTable`. -/
theorem pOnlyMisereF_win {α : Type*} [LinearOrder α] [LocallyFiniteOrder α] [Nonempty α]
    {a d : ℕ} {capFn : ℕ → ℕ → ℕ} (hcap : ∀ f g, capFn f g = cap a d f g)
    (ha : 1 ≤ a) (hd : 1 ≤ d) {pTable : BinTree BlockPos}
    {wTree : BinTree (List ℕ)} (hcert : checkPTreeMisereF capFn pTable pTable wTree = true)
    {r : List α} (hnd : r.Nodup) (hnt : ¬ IsTerminal a d r)
    {rootPos : BlockPos} (hm : Matches a d r rootPos)
    {w : ℕ} (hw : checkMisereReplyF capFn pTable rootPos w = true) :
    MisereWin a d r := by
  have hw' := checkMisereReplyF_sound hcap hw
  unfold checkMisereReply at hw'
  dsimp only at hw'
  set dec := decodeMove w
  set fg := dec.1
  set bl := dec.2.1
  set ab := dec.2.2.1
  set targetP := dec.2.2.2
  cases hlook : lookupBlock rootPos fg with
  | none => simp [hlook] at hw'
  | some sz =>
    simp only [hlook, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hw'
    rcases hw' with ⟨hsp, ht_match⟩
    cases hgetp : pTable.get? targetP with
    | none => simp [hgetp] at ht_match
    | some ppos =>
      simp only [hgetp, beq_iff_eq] at ht_match
      obtain ⟨v, hv, hnt1, hm1⟩ := matches_append_backward hm hnt hlook hsp
      rw [ht_match] at hm1
      have hnd1 : (r ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton v, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
      exact MisereWin.mk v hv hnt1
        (pOnlyMisereF_loss hcap ha hd hcert hnd1 hnt1 hgetp hm1)

/-! ### 4. Shard Composition Helpers for `checkPTreeMisereF` -/

theorem checkPTreeMisereF_node2 {capFn : ℕ → ℕ → ℕ} {root : BinTree BlockPos}
    {p : BlockPos} {pl pr : BinTree BlockPos}
    {w : List ℕ} {wl wr : BinTree (List ℕ)}
    (h0 : checkPNodeMisereF capFn root p w = true)
    (hl : checkPTreeMisereF capFn root pl wl = true)
    (hr : checkPTreeMisereF capFn root pr wr = true) :
    checkPTreeMisereF capFn root (.node p pl pr) (.node w wl wr) = true := by
  simp [checkPTreeMisereF, h0, hl, hr]

theorem checkPTreeMisereF_node4 {capFn : ℕ → ℕ → ℕ} {root : BinTree BlockPos}
    {p pL pR : BlockPos} {pLL pLR pRL pRR : BinTree BlockPos}
    {w wL wR : List ℕ} {wLL wLR wRL wRR : BinTree (List ℕ)}
    (h0 : checkPNodeMisereF capFn root p w = true)
    (hL : checkPNodeMisereF capFn root pL wL = true)
    (hR : checkPNodeMisereF capFn root pR wR = true)
    (hLL : checkPTreeMisereF capFn root pLL wLL = true)
    (hLR : checkPTreeMisereF capFn root pLR wLR = true)
    (hRL : checkPTreeMisereF capFn root pRL wRL = true)
    (hRR : checkPTreeMisereF capFn root pRR wRR = true) :
    checkPTreeMisereF capFn root
      (.node p (.node pL pLL pLR) (.node pR pRL pRR))
      (.node w (.node wL wLL wLR) (.node wR wRL wRR)) = true :=
  checkPTreeMisereF_node2 h0
    (checkPTreeMisereF_node2 hL hLL hLR)
    (checkPTreeMisereF_node2 hR hRL hRR)

theorem checkPTreeMisereF_node8 {capFn : ℕ → ℕ → ℕ} {root : BinTree BlockPos}
    {p pL pR pLL pLR pRL pRR : BlockPos}
    {p0 p1 p2 p3 p4 p5 p6 p7 : BinTree BlockPos}
    {w wL wR wLL wLR wRL wRR : List ℕ}
    {w0 w1 w2 w3 w4 w5 w6 w7 : BinTree (List ℕ)}
    (h0 : checkPNodeMisereF capFn root p w = true)
    (hL : checkPNodeMisereF capFn root pL wL = true)
    (hR : checkPNodeMisereF capFn root pR wR = true)
    (hLL : checkPNodeMisereF capFn root pLL wLL = true)
    (hLR : checkPNodeMisereF capFn root pLR wLR = true)
    (hRL : checkPNodeMisereF capFn root pRL wRL = true)
    (hRR : checkPNodeMisereF capFn root pRR wRR = true)
    (s0 : checkPTreeMisereF capFn root p0 w0 = true)
    (s1 : checkPTreeMisereF capFn root p1 w1 = true)
    (s2 : checkPTreeMisereF capFn root p2 w2 = true)
    (s3 : checkPTreeMisereF capFn root p3 w3 = true)
    (s4 : checkPTreeMisereF capFn root p4 w4 = true)
    (s5 : checkPTreeMisereF capFn root p5 w5 = true)
    (s6 : checkPTreeMisereF capFn root p6 w6 = true)
    (s7 : checkPTreeMisereF capFn root p7 w7 = true) :
    checkPTreeMisereF capFn root
      (.node p (.node pL (.node pLL p0 p1) (.node pLR p2 p3))
               (.node pR (.node pRL p4 p5) (.node pRR p6 p7)))
      (.node w (.node wL (.node wLL w0 w1) (.node wLR w2 w3))
               (.node wR (.node wRL w4 w5) (.node wRR w6 w7))) = true :=
  checkPTreeMisereF_node2 h0
    (checkPTreeMisereF_node4 hL hLL hLR s0 s1 s2 s3)
    (checkPTreeMisereF_node4 hR hRL hRR s4 s5 s6 s7)

/-! ### 5. Precomputed `O(1)` Cap Tables for `(8, 4)`, `(9, 4)`, `(6, 5)` -/

def cap84 (f g : ℕ) : ℕ :=
  match g with
  | 0 =>
    match f with
    | 0 => 119 | 1 => 83 | 2 => 55 | 3 => 34 | 4 => 19 | 5 => 9 | 6 => 3 | _ => 0
  | 1 =>
    match f with
    | 0 => 35  | 1 => 27 | 2 => 20 | 3 => 14 | 4 => 9  | 5 => 5 | 6 => 2 | _ => 0
  | 2 =>
    match f with
    | 0 => 7   | 1 => 6  | 2 => 5  | 3 => 4  | 4 => 3  | 5 => 2 | 6 => 1 | _ => 0
  | _ => 0

theorem cap84_eq (f g : ℕ) : cap84 f g = cap 8 4 f g := by
  rcases g with _ | _ | _ | g <;>
  rcases f with _ | _ | _ | _ | _ | _ | _ | f <;>
  rfl

def cap94 (f g : ℕ) : ℕ :=
  match g with
  | 0 =>
    match f with
    | 0 => 164 | 1 => 119 | 2 => 83 | 3 => 55 | 4 => 34 | 5 => 19 | 6 => 9 | 7 => 3 | _ => 0
  | 1 =>
    match f with
    | 0 => 44  | 1 => 35  | 2 => 27 | 3 => 20 | 4 => 14 | 5 => 9  | 6 => 5 | 7 => 2 | _ => 0
  | 2 =>
    match f with
    | 0 => 8   | 1 => 7   | 2 => 6  | 3 => 5  | 4 => 4  | 5 => 3  | 6 => 2 | 7 => 1 | _ => 0
  | _ => 0

theorem cap94_eq (f g : ℕ) : cap94 f g = cap 9 4 f g := by
  rcases g with _ | _ | _ | g <;>
  rcases f with _ | _ | _ | _ | _ | _ | _ | _ | f <;>
  rfl

def cap65 (f g : ℕ) : ℕ :=
  match g with
  | 0 =>
    match f with
    | 0 => 125 | 1 => 69 | 2 => 34 | 3 => 14 | 4 => 4 | _ => 0
  | 1 =>
    match f with
    | 0 => 55  | 1 => 34 | 2 => 19 | 3 => 9  | 4 => 3 | _ => 0
  | 2 =>
    match f with
    | 0 => 20  | 1 => 14 | 2 => 9  | 3 => 5  | 4 => 2 | _ => 0
  | 3 =>
    match f with
    | 0 => 5   | 1 => 4  | 2 => 3  | 3 => 2  | 4 => 1 | _ => 0
  | _ => 0

theorem cap65_eq (f g : ℕ) : cap65 f g = cap 6 5 f g := by
  rcases g with _ | _ | _ | _ | g <;>
  rcases f with _ | _ | _ | _ | _ | f <;>
  rfl

end RunGameZ
