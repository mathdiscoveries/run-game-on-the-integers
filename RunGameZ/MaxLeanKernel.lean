/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.Defs
public import RunGameZ.DenseGame
public import RunGameZ.BlockGame
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Tactic

/-!
# Pure-Kernel Max-Lean Engines and Structural Theorems for `RunGameZ`

Extends the core library (`RunGameZ/Defs.lean`, `DenseGame.lean`,
`BlockGame.lean`) without modifying any existing file. All proofs use Lean 4's
pure kernel (`0 sorry`, `0 native_decide`, standard 3 axioms only).

## Main Components
1. **Normal-play smallest-card lifting on `ℕ`** (`nat_normal_lift`):
   `NormalLoss a d ([] : List ℕ) → NormalWin (a + 1) d ([] : List ℕ)` for `1 ≤ a, 2 ≤ d`.
   Immediately gives `NormalWin 7 5 ([] : List ℕ)` from `NormalLoss 6 5 ([] : List ℕ)`
   and `NormalWin (2k+1) 3 ([] : List ℕ)` from `NormalLoss (2k) 3 ([] : List ℕ)`.
2. **Analytic solution of `misere (k, 2)` and `normal (a, 3)` on `ℚ` and `ℤ`**:
   For every `[LinearOrder α] [Nonempty α] [NoMinOrder α] [NoMaxOrder α]`, `NormalWin a 3 []`
   holds for odd `a ≥ 3` and `NormalLoss a 3 []` holds for even `a ≥ 2`.
3. **Translation invariance on `ℤ` and two-move fiber realizations**:
   `misere_translate_int`, `misereWin_nil_iff_misereLoss_singleton_zero`,
   `matches_two_int_neg`, `matches_two_int_pos`.
4. **Finite-deck realization on `Fin n`** (`matches_nil_fin`, `matches_nil_fin_ge`):
   For `2 ≤ a`, `2 ≤ d`, and `1 ≤ n`, `matches_nil_fin` proves the general min-based
   realization `Matches a d ([] : List (Fin n)) [((0, 0), .fin (min n (cap a d 0 0)))]`;
   for `2 ≤ a`, `2 ≤ d`, and `n ≥ cap a d 0 0`, `matches_nil_fin_ge` specializes this to
   the capped singleton root block `Matches a d ([] : List (Fin n)) [((0, 0), .fin (cap a d 0 0))]`,
   allowing a single verified certificate to prove `∀ n ≥ cap a d 0 0, MisereWin a d []`.
5. **Sharded `P`-only Misère Certificate Checker** (`checkPTreeMisere`, `pOnlyMisere_sound`):
   Stores only P-positions in `BinTree BlockPos` and bit-packed `Nat` winning-reply
   witnesses (using kernel-primitive `Nat.div`/`Nat.mod`), supporting arbitrary
   binary-tree sharding across small modules.
6. **Exact Sharp Half-Lemma S (`SharpHalfN`) for Normal Play on `ℕ`** (`MatchesHalfN`,
   `checkPTreeHalfN`, `pOnlyHalfN_sound`, for `3 ≤ a`, `2 ≤ d`):
   On any `[LinearOrder α] [LocallyFiniteOrder α] [Nonempty α] [NoMaxOrder α]` (e.g. `ℕ`),
   every rising `(a - 1)`-run gives the opponent an immediate winning move via `exists_gt_all`.
   Hence labels with `f + 2 ≥ a` are misère-dead (cap `0`), while playing in `g = d - 2`
   is safe iff no unused card lies strictly below the played card (`bl = .fin 0` at the
   head block of `pos`). The exact cap is `RunGameZ.cap (a - 1) d`, reducing the
   `normal (6, 5)` on `ℕ` root cap from `251` to `69` and its full `2,033,003`-state
   search to an `873`-P-node pure-kernel DAG.
-/

@[expose] public section

namespace RunGameZ

-- Compact public aliases for `BlockSize` constructors used inside certificate tables.
namespace BS
abbrev F := BlockSize.fin
abbrev L := BlockSize.lowInf
abbrev H := BlockSize.highInf
abbrev B := BlockSize.bothInf
end BS

/-! ### 1. Normal-Play Smallest-Card Lifting on `ℕ` -/

section NatNormalLift

theorem normal_shift_zero_cons {a d : ℕ} (hd : 2 ≤ d) :
    (∀ s : List ℕ, NormalWin a d s → NormalWin (a + 1) d (0 :: s.map (· + 1))) ∧
    (∀ s : List ℕ, NormalLoss a d s → NormalLoss (a + 1) d (0 :: s.map (· + 1))) := by
  refine ⟨fun s hw => ?_, fun s hl => ?_⟩
  · exact @NormalWin.rec ℕ _ a d
      (motive_1 := fun s _ => NormalWin (a + 1) d (0 :: s.map (· + 1)))
      (motive_2 := fun s _ => NormalLoss (a + 1) d (0 :: s.map (· + 1)))
      (fun {s} x hx ht => by
        have hx' : x + 1 ∉ 0 :: s.map (· + 1) := by
          simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          exact ⟨by omega, fun y hy h => hx ((Nat.succ.inj h) ▸ hy)⟩
        have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by simp
        refine NormalWin.term (x + 1) hx' ?_
        rw [happ, isTerminal_zero_cons_shift hd]
        exact ht)
      (fun {s} x hx hnt _ ih => by
        have hx' : x + 1 ∉ 0 :: s.map (· + 1) := by
          simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          exact ⟨by omega, fun y hy h => hx ((Nat.succ.inj h) ▸ hy)⟩
        have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by simp
        refine NormalWin.step (x + 1) hx' ?_ ?_
        · rw [happ, isTerminal_zero_cons_shift hd]; exact hnt
        · rw [happ]; exact ih)
      (fun {s} hne hnt _ ih => by
        rcases hne with ⟨x₀, hx₀⟩
        have hx₀' : x₀ + 1 ∉ 0 :: s.map (· + 1) := by
          simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          exact ⟨by omega, fun y hy h => hx₀ ((Nat.succ.inj h) ▸ hy)⟩
        refine NormalLoss.mk ⟨x₀ + 1, hx₀'⟩ (fun y hy => ?_) (fun y hy => ?_)
        · cases y with
          | zero => exact absurd List.mem_cons_self hy
          | succ x =>
            have hx : x ∉ s := fun h => hy (List.mem_cons_of_mem 0 (List.mem_map_of_mem h))
            have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by simp
            rw [happ, isTerminal_zero_cons_shift hd]
            exact hnt x hx
        · cases y with
          | zero => exact absurd List.mem_cons_self hy
          | succ x =>
            have hx : x ∉ s := fun h => hy (List.mem_cons_of_mem 0 (List.mem_map_of_mem h))
            have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by simp
            rw [happ]
            exact ih x hx)
      s hw
  · exact @NormalLoss.rec ℕ _ a d
      (motive_1 := fun s _ => NormalWin (a + 1) d (0 :: s.map (· + 1)))
      (motive_2 := fun s _ => NormalLoss (a + 1) d (0 :: s.map (· + 1)))
      (fun {s} x hx ht => by
        have hx' : x + 1 ∉ 0 :: s.map (· + 1) := by
          simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          exact ⟨by omega, fun y hy h => hx ((Nat.succ.inj h) ▸ hy)⟩
        have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by simp
        refine NormalWin.term (x + 1) hx' ?_
        rw [happ, isTerminal_zero_cons_shift hd]
        exact ht)
      (fun {s} x hx hnt _ ih => by
        have hx' : x + 1 ∉ 0 :: s.map (· + 1) := by
          simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          exact ⟨by omega, fun y hy h => hx ((Nat.succ.inj h) ▸ hy)⟩
        have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by simp
        refine NormalWin.step (x + 1) hx' ?_ ?_
        · rw [happ, isTerminal_zero_cons_shift hd]; exact hnt
        · rw [happ]; exact ih)
      (fun {s} hne hnt _ ih => by
        rcases hne with ⟨x₀, hx₀⟩
        have hx₀' : x₀ + 1 ∉ 0 :: s.map (· + 1) := by
          simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          exact ⟨by omega, fun y hy h => hx₀ ((Nat.succ.inj h) ▸ hy)⟩
        refine NormalLoss.mk ⟨x₀ + 1, hx₀'⟩ (fun y hy => ?_) (fun y hy => ?_)
        · cases y with
          | zero => exact absurd List.mem_cons_self hy
          | succ x =>
            have hx : x ∉ s := fun h => hy (List.mem_cons_of_mem 0 (List.mem_map_of_mem h))
            have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by simp
            rw [happ, isTerminal_zero_cons_shift hd]
            exact hnt x hx
        · cases y with
          | zero => exact absurd List.mem_cons_self hy
          | succ x =>
            have hx : x ∉ s := fun h => hy (List.mem_cons_of_mem 0 (List.mem_map_of_mem h))
            have happ : (0 :: s.map (· + 1)) ++ [x + 1] = 0 :: (s ++ [x]).map (· + 1) := by simp
            rw [happ]
            exact ih x hx)
      s hl

/-- **Smallest-card lifting for normal play on `ℕ`**:
if Second Player wins normal `(a, d)` on `ℕ` (`1 ≤ a`, `2 ≤ d`), then First Player
wins normal `(a + 1, d)` on `ℕ` by opening with `0`. -/
theorem nat_normal_lift {a d : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d)
    (hloss : NormalLoss a d ([] : List ℕ)) :
    NormalWin (a + 1) d ([] : List ℕ) := by
  refine NormalWin.step 0 (by simp) ?_ ?_
  · change ¬ IsTerminal (a + 1) d (0 :: ([] : List ℕ).map (· + 1))
    rw [isTerminal_zero_cons_shift hd]
    exact not_isTerminal_nil ha (by omega)
  · exact (normal_shift_zero_cons hd).2 [] hloss

end NatNormalLift

/-! ### 2. Analytic Solution of `misere (k, 2)` and `normal (a, 3)` on Endpoint-Free Orders -/

section AnalyticD2D3

variable {α : Type*} [LinearOrder α]

private theorem hasDecRun_two_iff_not_pairwise_lt {r : List α} (hnd : r.Nodup) :
    HasDecRun 2 r ↔ ¬ r.Pairwise (· < ·) := by
  constructor
  · rintro ⟨sub, hsub, hlen, hpw⟩ hlt
    have hlt_sub : sub.Pairwise (· < ·) := hlt.sublist hsub
    rcases sub with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
    rw [List.pairwise_cons] at hpw hlt_sub
    exact lt_asymm (hlt_sub.1 y List.mem_cons_self) (hpw.1 y List.mem_cons_self)
  · intro hnot
    induction r with
    | nil => exact (hnot List.Pairwise.nil).elim
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hnot
      by_cases hall : ∀ y ∈ xs, x < y
      · have hnot' : ¬ xs.Pairwise (· < ·) := fun h => hnot ⟨hall, h⟩
        rcases ih hnd.2 hnot' with ⟨sub, hsub, hlen, hpw⟩
        exact ⟨sub, hsub.trans (List.sublist_cons_self x xs), hlen, hpw⟩
      · push Not at hall
        rcases hall with ⟨y, hy, hyx⟩
        have hlt : y < x := lt_of_le_of_ne hyx (fun heq => hnd.1 (heq ▸ hy))
        refine ⟨[x, y], ?_, rfl, ?_⟩
        · exact List.Sublist.cons_cons x (List.singleton_sublist.mpr hy)
        · exact List.Pairwise.cons (by simp [hlt]) (List.Pairwise.cons (by simp) List.Pairwise.nil)

private theorem isTerminal_k_2_iff {k : ℕ} {r : List α} (hnd : r.Nodup) :
    IsTerminal k 2 r ↔ ¬ r.Pairwise (· < ·) ∨ k ≤ r.length := by
  constructor
  · rintro (⟨sub, hsub, hlen, _⟩ | hdec)
    · exact Or.inr (hlen ▸ hsub.length_le)
    · exact Or.inl ((hasDecRun_two_iff_not_pairwise_lt hnd).mp hdec)
  · rintro (hnot | hlen)
    · exact Or.inr ((hasDecRun_two_iff_not_pairwise_lt hnd).mpr hnot)
    · by_cases hpw : r.Pairwise (· < ·)
      · left
        refine ⟨r.take k, List.take_sublist k r, by simp [hlen],
          hpw.sublist (List.take_sublist k r)⟩
      · exact Or.inr ((hasDecRun_two_iff_not_pairwise_lt hnd).mpr hpw)

private theorem misere_k_2_step [Nonempty α] [NoMaxOrder α] {k : ℕ} (_hk : 1 ≤ k) :
    ∀ m : ℕ, ∀ r : List α, r.Nodup → r.Pairwise (· < ·) → r.length + m + 1 = k →
      (Even m → MisereLoss k 2 r) ∧ (Odd m → MisereWin k 2 r) := by
  intro m
  induction m with
  | zero =>
    intro r hnd hpw hlen
    refine ⟨fun _ => MisereLoss.mk (fun x hx hnt => ?_), fun hodd => by simp at hodd⟩
    have hnd' : (r ++ [x]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton x, fun y hy z hz => by
        simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx (h ▸ hy)⟩
    have hterm : IsTerminal k 2 (r ++ [x]) :=
      (isTerminal_k_2_iff hnd').mpr (Or.inr (by simp; omega))
    exact absurd hterm hnt
  | succ m ih =>
    intro r hnd hpw hlen
    constructor
    · intro heven
      refine MisereLoss.mk (fun x hx hnt => ?_)
      have hnd' : (r ++ [x]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton x, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx (h ▸ hy)⟩
      have hpw' : (r ++ [x]).Pairwise (· < ·) := by
        by_contra hnot
        exact hnt ((isTerminal_k_2_iff hnd').mpr (Or.inl hnot))
      have hodd : Odd m := by
        rcases heven with ⟨t, ht⟩
        exact ⟨t - 1, by omega⟩
      exact (ih (r ++ [x]) hnd' hpw' (by simp; omega)).2 hodd
    · intro hodd
      obtain ⟨x, hxgt⟩ := exists_gt_all r
      have hx : x ∉ r := fun h => lt_irrefl x (hxgt x h)
      have hnd' : (r ++ [x]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton x, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hx (h ▸ hy)⟩
      have hpw' : (r ++ [x]).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        exact ⟨hpw, List.pairwise_singleton _ _, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact hxgt y hy⟩
      have hnt' : ¬ IsTerminal k 2 (r ++ [x]) := by
        rw [isTerminal_k_2_iff hnd']
        push Not
        exact ⟨hpw', by simp; omega⟩
      have heven : Even m := by
        rcases hodd with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      exact MisereWin.mk x hx hnt' ((ih (r ++ [x]) hnd' hpw' (by simp; omega)).1 heven)

/-- On any nonempty linear order with no greatest element (`ℚ`, `ℤ`, `ℕ`),
First Player wins misère `(k, 2)` for every even `k ≥ 2`. -/
theorem misere_k_2_even_win [Nonempty α] [NoMaxOrder α] {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    MisereWin k 2 ([] : List α) := by
  have hodd : Odd (k - 1) := by rcases he with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
  exact (misere_k_2_step (by omega) (k - 1) [] List.nodup_nil List.Pairwise.nil (by simp; omega)).2 hodd

/-- On any nonempty linear order with no greatest element (`ℚ`, `ℤ`, `ℕ`),
Second Player wins misère `(k, 2)` for every odd `k ≥ 1`. -/
theorem misere_k_2_odd_loss [Nonempty α] [NoMaxOrder α] {k : ℕ} (hk : 1 ≤ k) (ho : Odd k) :
    MisereLoss k 2 ([] : List α) := by
  have heven : Even (k - 1) := by rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
  exact (misere_k_2_step hk (k - 1) [] List.nodup_nil List.Pairwise.nil (by simp; omega)).1 heven

/-- On any nonempty endpoint-free linear order (`ℚ`, `ℤ`), First Player wins normal `(a, 3)`
for every odd `a ≥ 3` (via Lemma S + `misere_k_2_even_win`). -/
theorem normal_a_3_odd_win [Nonempty α] [NoMinOrder α] [NoMaxOrder α]
    {a : ℕ} (ha : 3 ≤ a) (ho : Odd a) :
    NormalWin a 3 ([] : List α) := by
  have he : Even (a - 1) := by rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
  exact (normal_iff_misere_nil (α := α) (a := a) (d := 3) (by omega) (by omega)).1.mpr
    (misere_k_2_even_win (by omega) he)

/-- On any nonempty endpoint-free linear order (`ℚ`, `ℤ`), Second Player wins normal `(a, 3)`
for every even `a ≥ 2` (via Lemma S + `misere_k_2_odd_loss`). -/
theorem normal_a_3_even_loss [Nonempty α] [NoMinOrder α] [NoMaxOrder α]
    {a : ℕ} (ha : 2 ≤ a) (he : Even a) :
    NormalLoss a 3 ([] : List α) := by
  have ho : Odd (a - 1) := by rcases he with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
  exact (normal_iff_misere_nil (α := α) (a := a) (d := 3) (by omega) (by omega)).2.mpr
    (misere_k_2_odd_loss (by omega) ho)

end AnalyticD2D3

/-! ### 3. Translation Invariance on `ℤ` and Two-Move Realizations -/

section IntTranslate

theorem hasIncRun_map_add (a : ℕ) (c : ℤ) (r : List ℤ) :
    HasIncRun a (r.map (· + c)) ↔ HasIncRun a r := by
  constructor
  · rintro ⟨sub, hsub, hlen, hpw⟩
    refine ⟨sub.map (· - c), ?_, by simp [hlen], ?_⟩
    · have hm := hsub.map (· - c)
      simpa [List.map_map, Function.comp_def] using hm
    · rw [List.pairwise_map]; exact hpw.imp (fun h => by omega)
  · rintro ⟨sub, hsub, hlen, hpw⟩
    refine ⟨sub.map (· + c), hsub.map (· + c), by simp [hlen], ?_⟩
    rw [List.pairwise_map]; exact hpw.imp (fun h => by omega)

theorem hasDecRun_map_add (d : ℕ) (c : ℤ) (r : List ℤ) :
    HasDecRun d (r.map (· + c)) ↔ HasDecRun d r := by
  constructor
  · rintro ⟨sub, hsub, hlen, hpw⟩
    refine ⟨sub.map (· - c), ?_, by simp [hlen], ?_⟩
    · have hm := hsub.map (· - c)
      simpa [List.map_map, Function.comp_def] using hm
    · rw [List.pairwise_map]; exact hpw.imp (fun h => by omega)
  · rintro ⟨sub, hsub, hlen, hpw⟩
    refine ⟨sub.map (· + c), hsub.map (· + c), by simp [hlen], ?_⟩
    rw [List.pairwise_map]; exact hpw.imp (fun h => by omega)

theorem isTerminal_map_add (a d : ℕ) (c : ℤ) (r : List ℤ) :
    IsTerminal a d (r.map (· + c)) ↔ IsTerminal a d r := by
  simp only [IsTerminal, hasIncRun_map_add, hasDecRun_map_add]

theorem misere_translate_int (a d : ℕ) (c : ℤ) :
    (∀ r : List ℤ, MisereWin a d r → MisereWin a d (r.map (· + c))) ∧
    (∀ r : List ℤ, MisereLoss a d r → MisereLoss a d (r.map (· + c))) := by
  refine ⟨fun r hw => ?_, fun r hl => ?_⟩
  · exact @MisereWin.rec ℤ _ a d
      (motive_1 := fun r _ => MisereWin a d (r.map (· + c)))
      (motive_2 := fun r _ => MisereLoss a d (r.map (· + c)))
      (fun {r} x hx hnt _ ih => by
        have hx' : x + c ∉ r.map (· + c) := by
          simp only [List.mem_map, not_exists, not_and]
          intro y hy h; exact hx ((by omega : y = x) ▸ hy)
        have happ : r.map (· + c) ++ [x + c] = (r ++ [x]).map (· + c) := by simp
        refine MisereWin.mk (x + c) hx' ?_ ?_
        · rw [happ, isTerminal_map_add]; exact hnt
        · rw [happ]; exact ih)
      (fun {r} _ ih => by
        refine MisereLoss.mk (fun y hy hnt => ?_)
        have hx : y - c ∉ r := by
          intro hmem; apply hy
          rw [List.mem_map]; exact ⟨y - c, hmem, by omega⟩
        have happ : r.map (· + c) ++ [y] = (r ++ [y - c]).map (· + c) := by simp
        rw [happ] at hnt ⊢
        rw [isTerminal_map_add] at hnt
        exact ih (y - c) hx hnt)
      r hw
  · exact @MisereLoss.rec ℤ _ a d
      (motive_1 := fun r _ => MisereWin a d (r.map (· + c)))
      (motive_2 := fun r _ => MisereLoss a d (r.map (· + c)))
      (fun {r} x hx hnt _ ih => by
        have hx' : x + c ∉ r.map (· + c) := by
          simp only [List.mem_map, not_exists, not_and]
          intro y hy h; exact hx ((by omega : y = x) ▸ hy)
        have happ : r.map (· + c) ++ [x + c] = (r ++ [x]).map (· + c) := by simp
        refine MisereWin.mk (x + c) hx' ?_ ?_
        · rw [happ, isTerminal_map_add]; exact hnt
        · rw [happ]; exact ih)
      (fun {r} _ ih => by
        refine MisereLoss.mk (fun y hy hnt => ?_)
        have hx : y - c ∉ r := by
          intro hmem; apply hy
          rw [List.mem_map]; exact ⟨y - c, hmem, by omega⟩
        have happ : r.map (· + c) ++ [y] = (r ++ [y - c]).map (· + c) := by simp
        rw [happ] at hnt ⊢
        rw [isTerminal_map_add] at hnt
        exact ih (y - c) hx hnt)
      r hl

/-- On `ℤ`, for `2 ≤ a` and `2 ≤ d`, First Player wins misère `(a, d)` from `[]` iff
`[0]` is a losing position for the player to move (Second Player after the opening `0`). -/
theorem misereWin_nil_iff_misereLoss_singleton_zero {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) :
    MisereWin a d ([] : List ℤ) ↔ MisereLoss a d ([0] : List ℤ) := by
  constructor
  · intro hw
    cases hw with
    | mk x _ _ hloss =>
      have h := (misere_translate_int a d (-x)).2 [x] hloss
      simpa using h
  · intro hl
    refine MisereWin.mk 0 (by simp) ?_ hl
    rintro (⟨sub, hsub, hlen, _⟩ | ⟨sub, hsub, hlen, _⟩) <;>
      · have := hsub.length_le; simp at this; omega

/-- If First Player wins misère `(a, d)` on `ℤ` (`a, d ≥ 3`), then NO second move `x ≠ 0`
after opening `0` can win for Second Player. -/
theorem misere_no_winning_reply_of_win {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d)
    (hw : MisereWin a d ([] : List ℤ)) (x : ℤ) (hx : x ≠ 0) :
    MisereWin a d ([0, x] : List ℤ) := by
  have hl0 := (misereWin_nil_iff_misereLoss_singleton_zero (by omega) (by omega)).mp hw
  cases hl0 with
  | mk hall =>
    have hnt : ¬ IsTerminal a d ([0] ++ [x]) := by
      rintro (⟨sub, hsub, hlen, _⟩ | ⟨sub, hsub, hlen, _⟩) <;>
        · have := hsub.length_le; simp at this; omega
    exact hall x (by simp [hx]) hnt

/-- Exact `Matches` realization of `[0, x]` on `ℤ` when `x < 0` (`3 ≤ a`, `3 ≤ d`, `k = (-x - 1).toNat`). -/
theorem matches_two_int_neg {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d) {x : ℤ} (hx : x < 0) :
    Matches a d ([0, x] : List ℤ)
      (stepBlock a d [((0, 1), .lowInf), ((1, 0), .highInf)] (0, 1) .lowInf
        (.fin (min (-x - 1).toNat (cap a d 1 1)))) := by
  have h1 : Matches a d ([0] : List ℤ) [((0, 1), .lowInf), ((1, 0), .highInf)] := by
    have hnil := matches_nil_int (a := a) (d := d) (by omega) (by omega)
    have hv0 : (0 : ℤ) ∈ Fiber ([] : List ℤ) 0 0 := ⟨by simp, incEnd_nil 0, decEnd_nil 0⟩
    have hbl : 1 ≤ cap a d 0 1 →
        SizeMatches (cap a d 0 1) {u ∈ Fiber ([] : List ℤ) 0 0 | u < 0}
          (capSize (cap a d 0 1) .lowInf) := by
      intro hc
      have hc0 : (cap a d 0 1 == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.lowInf hc ?_ ⟨0, fun u hu => le_of_lt hu.2⟩
      intro b; exact ⟨min b 0 - 1, ⟨⟨by simp, incEnd_nil _, decEnd_nil _⟩, by omega⟩, by omega⟩
    have hab : 1 ≤ cap a d 1 0 →
        SizeMatches (cap a d 1 0) {u ∈ Fiber ([] : List ℤ) 0 0 | 0 < u}
          (capSize (cap a d 1 0) .highInf) := by
      intro hc
      have hc0 : (cap a d 1 0 == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.highInf hc ⟨0, fun u hu => le_of_lt hu.2⟩ ?_
      intro B; exact ⟨max B 0 + 1, ⟨⟨by simp, incEnd_nil _, decEnd_nil _⟩, by omega⟩, by omega⟩
    have hm := matches_stepBlock (fg := (0, 0)) hnil hv0 hbl hab
    have hstep : stepBlock a d [((0, 0), .bothInf)] (0, 0) .lowInf .highInf =
        [((0, 1), .lowInf), ((1, 0), .highInf)] := by
      have hc1 : cap a d 0 1 ≠ 0 := by have := cap_pos (a := a) (d := d) (f := 0) (g := 1) (by omega) (by omega); omega
      have hc2 : cap a d 1 0 ≠ 0 := by have := cap_pos (a := a) (d := d) (f := 1) (g := 0) (by omega) (by omega); omega
      simp [stepBlock, insertBlock, capSize, insertBlockGo, labelLt, beq_false_of_ne hc1, beq_false_of_ne hc2]
    simpa [hstep] using hm
  have hfib_x : x ∈ Fiber ([0] : List ℤ) 0 1 := by
    refine ⟨by simp; omega, ?_, ?_⟩
    · change incEnd ([] ++ [0]) x = 0
      have hnot : ¬ (0 : ℤ) < x := by omega
      rw [incEnd_append_singleton, incEnd_nil]; simp [hnot]
    · change decEnd ([] ++ [0]) x = 1
      rw [decEnd_append_singleton, decEnd_nil, decEnd_nil]; simp [hx]
  have hfib_eq : Fiber ([0] : List ℤ) 0 1 = {u : ℤ | u < 0} := by
    ext u
    simp only [Fiber, Set.mem_ofPred_eq, List.mem_singleton]
    constructor
    · rintro ⟨hne, _, hdec⟩
      change decEnd ([] ++ [0]) u = 1 at hdec
      rw [decEnd_append_singleton, decEnd_nil, decEnd_nil] at hdec
      by_cases hlt : u < 0
      · exact hlt
      · simp only [hlt, ↓reduceIte] at hdec; omega
    · intro hlt
      refine ⟨by omega, ?_, ?_⟩
      · change incEnd ([] ++ [0]) u = 0
        have hnot : ¬ (0 : ℤ) < u := by omega
        rw [incEnd_append_singleton, incEnd_nil]; simp [hnot]
      · change decEnd ([] ++ [0]) u = 1
        rw [decEnd_append_singleton, decEnd_nil, decEnd_nil]; simp [hlt]
  have hbl : 1 ≤ cap a d 0 2 →
      SizeMatches (cap a d 0 2) {u ∈ Fiber ([0] : List ℤ) 0 1 | u < x}
        (capSize (cap a d 0 2) .lowInf) := by
    intro hc
    have hc0 : (cap a d 0 2 == 0) = false := beq_false_of_ne (by omega)
    simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte, hfib_eq]
    refine SizeMatches.lowInf hc ?_ ⟨x, fun u hu => le_of_lt hu.2⟩
    intro b
    exact ⟨min b x - 1, ⟨show min b x - 1 < 0 by omega, by omega⟩, by omega⟩
  have hab : 1 ≤ cap a d 1 1 →
      SizeMatches (cap a d 1 1) {u ∈ Fiber ([0] : List ℤ) 0 1 | x < u}
        (capSize (cap a d 1 1) (.fin (min (-x - 1).toNat (cap a d 1 1)))) := by
    intro hc
    have hset : {u ∈ Fiber ([0] : List ℤ) 0 1 | x < u} = (↑(Finset.Ioo x 0) : Set ℤ) := by
      ext u; simp [hfib_eq, and_comm]
    rw [hset]
    have hfin : (↑(Finset.Ioo x 0) : Set ℤ).Finite := Set.toFinite _
    have hcard : (↑(Finset.Ioo x 0) : Set ℤ).ncard = (-x - 1).toNat := by
      rw [Set.ncard_coe_finset, Int.card_Ioo]
      omega
    rw [← hcard]
    exact sizeMatches_cap_fin hfin hc
  exact matches_stepBlock (fg := (0, 1)) h1 hfib_x hbl hab

/-- Exact `Matches` realization of `[0, x]` on `ℤ` when `x > 0` (`3 ≤ a`, `3 ≤ d`, `k = (x - 1).toNat`). -/
theorem matches_two_int_pos {a d : ℕ} (ha : 3 ≤ a) (hd : 3 ≤ d) {x : ℤ} (hx : 0 < x) :
    Matches a d ([0, x] : List ℤ)
      (stepBlock a d [((0, 1), .lowInf), ((1, 0), .highInf)] (1, 0)
        (.fin (min (x - 1).toNat (cap a d 1 1))) .highInf) := by
  have h1 : Matches a d ([0] : List ℤ) [((0, 1), .lowInf), ((1, 0), .highInf)] := by
    have hnil := matches_nil_int (a := a) (d := d) (by omega) (by omega)
    have hv0 : (0 : ℤ) ∈ Fiber ([] : List ℤ) 0 0 := ⟨by simp, incEnd_nil 0, decEnd_nil 0⟩
    have hbl : 1 ≤ cap a d 0 1 →
        SizeMatches (cap a d 0 1) {u ∈ Fiber ([] : List ℤ) 0 0 | u < 0}
          (capSize (cap a d 0 1) .lowInf) := by
      intro hc
      have hc0 : (cap a d 0 1 == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.lowInf hc ?_ ⟨0, fun u hu => le_of_lt hu.2⟩
      intro b; exact ⟨min b 0 - 1, ⟨⟨by simp, incEnd_nil _, decEnd_nil _⟩, by omega⟩, by omega⟩
    have hab : 1 ≤ cap a d 1 0 →
        SizeMatches (cap a d 1 0) {u ∈ Fiber ([] : List ℤ) 0 0 | 0 < u}
          (capSize (cap a d 1 0) .highInf) := by
      intro hc
      have hc0 : (cap a d 1 0 == 0) = false := beq_false_of_ne (by omega)
      simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
      refine SizeMatches.highInf hc ⟨0, fun u hu => le_of_lt hu.2⟩ ?_
      intro B; exact ⟨max B 0 + 1, ⟨⟨by simp, incEnd_nil _, decEnd_nil _⟩, by omega⟩, by omega⟩
    have hm := matches_stepBlock (fg := (0, 0)) hnil hv0 hbl hab
    have hstep : stepBlock a d [((0, 0), .bothInf)] (0, 0) .lowInf .highInf =
        [((0, 1), .lowInf), ((1, 0), .highInf)] := by
      have hc1 : cap a d 0 1 ≠ 0 := by have := cap_pos (a := a) (d := d) (f := 0) (g := 1) (by omega) (by omega); omega
      have hc2 : cap a d 1 0 ≠ 0 := by have := cap_pos (a := a) (d := d) (f := 1) (g := 0) (by omega) (by omega); omega
      simp [stepBlock, insertBlock, capSize, insertBlockGo, labelLt, beq_false_of_ne hc1, beq_false_of_ne hc2]
    simpa [hstep] using hm
  have hfib_x : x ∈ Fiber ([0] : List ℤ) 1 0 := by
    refine ⟨by simp; omega, ?_, ?_⟩
    · change incEnd ([] ++ [0]) x = 1
      rw [incEnd_append_singleton, incEnd_nil, incEnd_nil]; simp [hx]
    · change decEnd ([] ++ [0]) x = 0
      have hnot : ¬ x < 0 := by omega
      rw [decEnd_append_singleton, decEnd_nil]; simp [hnot]
  have hfib_eq : Fiber ([0] : List ℤ) 1 0 = {u : ℤ | 0 < u} := by
    ext u
    simp only [Fiber, Set.mem_ofPred_eq, List.mem_singleton]
    constructor
    · rintro ⟨hne, hinc, _⟩
      change incEnd ([] ++ [0]) u = 1 at hinc
      rw [incEnd_append_singleton, incEnd_nil, incEnd_nil] at hinc
      by_cases hlt : 0 < u
      · exact hlt
      · simp only [hlt, ↓reduceIte] at hinc; omega
    · intro hlt
      refine ⟨by omega, ?_, ?_⟩
      · change incEnd ([] ++ [0]) u = 1
        rw [incEnd_append_singleton, incEnd_nil, incEnd_nil]; simp [hlt]
      · change decEnd ([] ++ [0]) u = 0
        have hnot : ¬ u < 0 := by omega
        rw [decEnd_append_singleton, decEnd_nil]; simp [hnot]
  have hbl : 1 ≤ cap a d 1 1 →
      SizeMatches (cap a d 1 1) {u ∈ Fiber ([0] : List ℤ) 1 0 | u < x}
        (capSize (cap a d 1 1) (.fin (min (x - 1).toNat (cap a d 1 1)))) := by
    intro hc
    have hset : {u ∈ Fiber ([0] : List ℤ) 1 0 | u < x} = (↑(Finset.Ioo 0 x) : Set ℤ) := by
      ext u; simp [hfib_eq]
    rw [hset]
    have hfin : (↑(Finset.Ioo 0 x) : Set ℤ).Finite := Set.toFinite _
    have hcard : (↑(Finset.Ioo 0 x) : Set ℤ).ncard = (x - 1).toNat := by
      rw [Set.ncard_coe_finset, Int.card_Ioo]
      omega
    rw [← hcard]
    exact sizeMatches_cap_fin hfin hc
  have hab : 1 ≤ cap a d 2 0 →
      SizeMatches (cap a d 2 0) {u ∈ Fiber ([0] : List ℤ) 1 0 | x < u}
        (capSize (cap a d 2 0) .highInf) := by
    intro hc
    have hc0 : (cap a d 2 0 == 0) = false := beq_false_of_ne (by omega)
    simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte, hfib_eq]
    refine SizeMatches.highInf hc ⟨x, fun u hu => le_of_lt hu.2⟩ ?_
    intro B
    exact ⟨max B x + 1, ⟨show (0 : ℤ) < max B x + 1 by omega, by omega⟩, by omega⟩
  exact matches_stepBlock (fg := (1, 0)) h1 hfib_x hbl hab

end IntTranslate

/-! ### 4. Finite-Deck Realization on `Fin n` -/

section FinDeck

/-- General min-based empty-row realization on any finite deck `Fin n` for `2 ≤ a`, `2 ≤ d`,
and `1 ≤ n`: `Matches a d [] [((0, 0), .fin (min n (cap a d 0 0)))]`. For `2 ≤ a`, `2 ≤ d`,
and `n ≥ cap a d 0 0`, `matches_nil_fin_ge` below specializes this to the capped singleton
root block `[((0, 0), .fin (cap a d 0 0))]`. -/
theorem matches_nil_fin {a d n : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    Matches a d ([] : List (Fin n)) [((0, 0), .fin (min n (cap a d 0 0)))] := by
  refine ⟨by simp [SortedKeys], fun b hb => by
    simp only [List.mem_singleton] at hb; subst hb; dsimp only; omega, ?_⟩
  intro f g hf hg
  by_cases h0 : f = 0 ∧ g = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp only [lookupBlock, beq_self_eq_true, ↓reduceIte]
    have hc : 1 ≤ cap a d 0 0 := cap_pos hf hg
    have hfib : Fiber ([] : List (Fin n)) 0 0 = Set.univ := by
      ext x; simp [Fiber, incEnd_nil, decEnd_nil]
    rw [hfib]
    refine SizeMatches.fin (min n (cap a d 0 0)) (by omega) (Nat.min_le_right _ _)
      (Set.toFinite _) ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hne : (0, 0) ≠ (f, g) := fun h => h0 (by
      rcases Prod.mk.inj h with ⟨r1, r2⟩; exact ⟨r1.symm, r2.symm⟩)
    simp only [lookupBlock, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    refine SizeMatches.none ?_
    ext x
    simp only [Fiber, Set.mem_ofPred_eq, incEnd_nil, decEnd_nil, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h1, h2⟩
    exact h0 ⟨h1.symm, h2.symm⟩

theorem matches_nil_fin_ge {a d n : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (hn : cap a d 0 0 ≤ n) :
    Matches a d ([] : List (Fin n)) [((0, 0), .fin (cap a d 0 0))] := by
  have hc : 1 ≤ cap a d 0 0 := cap_pos (by omega) (by omega)
  have hm := matches_nil_fin (a := a) (d := d) (n := n) ha hd (by omega)
  rwa [Nat.min_eq_right hn] at hm

end FinDeck

/-! ### 5. Sharded `P`-Only Misère Certificate Checker -/

section POnlyMisere

/-- Tail-recursive order-preserving deduplication (`O(k^2)` for small `k`). -/
def dedupGo {β : Type*} [BEq β] (seen : List β) : List β → List β
  | [] => seen.reverse
  | x :: xs => if seen.contains x then dedupGo seen xs else dedupGo (x :: seen) xs

/-- Deduplicate a list while keeping first occurrences in order. -/
def dedupList {β : Type*} [BEq β] (xs : List β) : List β := dedupGo [] xs

private theorem mem_dedupGo {β : Type*} [BEq β] [LawfulBEq β] {x : β} :
    ∀ (seen xs : List β), (x ∈ seen ∨ x ∈ xs) → x ∈ dedupGo seen xs := by
  intro seen xs
  induction xs generalizing seen with
  | nil =>
    intro h
    rcases h with hs | hnil
    · simpa [dedupGo] using hs
    · simp at hnil
  | cons y ys ih =>
    intro h
    simp only [dedupGo]
    split_ifs with hcont
    · apply ih
      rcases h with hs | hmem
      · exact Or.inl hs
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hys
        · exact Or.inl (by simpa [List.contains_eq_mem] using hcont)
        · exact Or.inr hys
    · apply ih
      rcases h with hs | hmem
      · exact Or.inl (List.mem_cons_of_mem y hs)
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hys
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hys

theorem mem_dedupList {β : Type*} [BEq β] [LawfulBEq β] {x : β} {xs : List β}
    (hx : x ∈ xs) : x ∈ dedupList xs :=
  mem_dedupGo [] xs (Or.inr hx)

/-- Decode a compact `Nat` size code (`0..508 = fin n`, `509 = lowInf`, `510 = highInf`,
`511 = bothInf`). Uses kernel-primitive arithmetic only. -/
def decodeSize (c : ℕ) : BlockSize :=
  if c == 509 then .lowInf
  else if c == 510 then .highInf
  else if c == 511 then .bothInf
  else .fin c

/-- Decode a bit-packed `Nat` move witness `w = (((targetP * 16 + f) * 16 + g) * 512 + bl) * 512 + ab`
using kernel-primitive `Nat.div` and `Nat.mod` only. -/
def decodeMove (w : ℕ) : (ℕ × ℕ) × BlockSize × BlockSize × ℕ :=
  let ab := decodeSize (w % 512)
  let w1 := w / 512
  let bl := decodeSize (w1 % 512)
  let w2 := w1 / 512
  let g := w2 % 16
  let w3 := w2 / 16
  let f := w3 % 16
  let targetP := w3 / 16
  ((f, g), bl, ab, targetP)

/-- Verify a single packed winning-reply witness `w` for an N-position `q` in misère `(a, d)`. -/
def checkMisereReply (a d : ℕ) (pTable : BinTree BlockPos) (q : BlockPos) (w : ℕ) : Bool :=
  let (fg, bl, ab, targetP) := decodeMove w
  match lookupBlock q fg with
  | none => false
  | some sz =>
    (splits (cap a d fg.1 (fg.2 + 1)) (cap a d (fg.1 + 1) fg.2) sz).contains (bl, ab) &&
    match pTable.get? targetP with
    | some ppos => stepBlock a d q fg bl ab == ppos
    | none => false

/-- Check 1-to-1 witnesses for a list of deduplicated child N-positions `qs`. -/
def checkMisereReplies (a d : ℕ) (pTable : BinTree BlockPos) :
    List BlockPos → List ℕ → Bool
  | [], [] => true
  | q :: qs, w :: ws =>
    checkMisereReply a d pTable q w && checkMisereReplies a d pTable qs ws
  | _, _ => false

/-- Check a single P-node `pos` given its packed reply witnesses `ws`. -/
def checkPNodeMisere (a d : ℕ) (pTable : BinTree BlockPos) (pos : BlockPos) (ws : List ℕ) : Bool :=
  checkMisereReplies a d pTable (dedupList (allBlockMoves a d pos)) ws

/-- Check a `BinTree` shard of P-nodes against the shared `rootTable`. -/
def checkPTreeMisere (a d : ℕ) (rootTable : BinTree BlockPos) :
    BinTree BlockPos → BinTree (List ℕ) → Bool
  | .empty, .empty => true
  | .node pos pl pr, .node ws wl wr =>
    checkPNodeMisere a d rootTable pos ws &&
    checkPTreeMisere a d rootTable pl wl &&
    checkPTreeMisere a d rootTable pr wr
  | _, _ => false

theorem checkPTreeMisere_get? {a d : ℕ} {rootTable t : BinTree BlockPos}
    {wt : BinTree (List ℕ)} (h : checkPTreeMisere a d rootTable t wt = true) :
    ∀ {i : ℕ} {pos : BlockPos}, t.get? i = some pos →
      ∃ ws : List ℕ, checkPNodeMisere a d rootTable pos ws = true := by
  induction t generalizing wt with
  | empty => intro i pos hget; simp [BinTree.get?] at hget
  | node p pl pr ihl ihr =>
    cases wt with
    | empty => simp [checkPTreeMisere] at h
    | node ws wl wr =>
      simp only [checkPTreeMisere, Bool.and_eq_true] at h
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

private theorem checkMisereReplies_spec {a d : ℕ} {pTable : BinTree BlockPos}
    {qs : List BlockPos} {ws : List ℕ}
    (h : checkMisereReplies a d pTable qs ws = true) {q : BlockPos} (hq : q ∈ qs) :
    ∃ w : ℕ, checkMisereReply a d pTable q w = true := by
  induction qs generalizing ws with
  | nil => simp at hq
  | cons q₀ qs' ih =>
    cases ws with
    | nil => simp [checkMisereReplies] at h
    | cons w₀ ws' =>
      simp only [checkMisereReplies, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨w₀, h.1⟩
      · exact ih h.2 hq

/-- Pure-kernel soundness of a sharded `P`-only Misère certificate on ANY nonempty
locally finite linear order (covering `ℤ`, `ℕ`, and `Fin n`). -/
theorem pOnlyMisere_sound {α : Type*} [LinearOrder α] [LocallyFiniteOrder α] [Nonempty α]
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {pTable : BinTree BlockPos}
    (hall : ∀ i pos, pTable.get? i = some pos →
      ∃ ws, checkPNodeMisere a d pTable pos ws = true) :
    ∀ n : ℕ, ∀ r : List α, r.Nodup → ¬ IsTerminal a d r →
      (a - 1) * (d - 1) + 1 - r.length ≤ n →
      ∀ i pos, pTable.get? i = some pos → Matches a d r pos → MisereLoss a d r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hnd hnt hlen i pos hget hm
    obtain ⟨ws, hws⟩ := hall i pos hget
    refine MisereLoss.mk (fun v hv hnt1 => ?_)
    obtain ⟨q, hq_mem, hm1⟩ := matches_append_forward hm hnt hv hnt1
    have hq_dedup : q ∈ dedupList (allBlockMoves a d pos) := mem_dedupList hq_mem
    obtain ⟨w, hw⟩ := checkMisereReplies_spec hws hq_dedup
    unfold checkMisereReply at hw
    dsimp only at hw
    set dec := decodeMove w
    set fg := dec.1
    set bl := dec.2.1
    set ab := dec.2.2.1
    set targetP := dec.2.2.2
    cases hlook : lookupBlock q fg with
    | none => simp [hlook] at hw
    | some sz =>
      simp only [hlook, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hw
      rcases hw with ⟨hsp, ht_match⟩
      cases hgetp : pTable.get? targetP with
      | none => simp [hgetp] at ht_match
      | some ppos =>
        simp only [hgetp, beq_iff_eq] at ht_match
        obtain ⟨u, hu, hnt2, hm2⟩ := matches_append_backward hm1 hnt1 hlook hsp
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
          exact hnt2 (erdos_szekeres_run ha hd hnd2 (by omega))
        have hlt_n : (a - 1) * (d - 1) + 1 - ((r ++ [v]) ++ [u]).length < n := by
          simp only [List.length_append, List.length_singleton] at hlen2 hlen ⊢
          omega
        exact MisereWin.mk u hu hnt2
          (ih _ hlt_n ((r ++ [v]) ++ [u]) hnd2 hnt2 le_rfl targetP ppos hgetp hm2)

/-- Prove `MisereLoss a d r` from a verified `P`-only tree certificate whose entry `idx`
matches `r`. -/
theorem pOnlyMisere_loss {α : Type*} [LinearOrder α] [LocallyFiniteOrder α] [Nonempty α]
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {pTable : BinTree BlockPos}
    {wTree : BinTree (List ℕ)} (hcert : checkPTreeMisere a d pTable pTable wTree = true)
    {r : List α} (hnd : r.Nodup) (hnt : ¬ IsTerminal a d r)
    {idx : ℕ} {pos : BlockPos} (hget : pTable.get? idx = some pos) (hm : Matches a d r pos) :
    MisereLoss a d r :=
  pOnlyMisere_sound ha hd (fun _ _ hg => checkPTreeMisere_get? hcert hg)
    ((a - 1) * (d - 1) + 1 - r.length) r hnd hnt le_rfl idx pos hget hm

/-- Prove `MisereWin a d r` from a verified `P`-only tree certificate plus ONE packed
winning opening move `w` from `rootPos` into `pTable`. -/
theorem pOnlyMisere_win {α : Type*} [LinearOrder α] [LocallyFiniteOrder α] [Nonempty α]
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) {pTable : BinTree BlockPos}
    {wTree : BinTree (List ℕ)} (hcert : checkPTreeMisere a d pTable pTable wTree = true)
    {r : List α} (hnd : r.Nodup) (hnt : ¬ IsTerminal a d r)
    {rootPos : BlockPos} (hm : Matches a d r rootPos)
    {w : ℕ} (hw : checkMisereReply a d pTable rootPos w = true) :
    MisereWin a d r := by
  unfold checkMisereReply at hw
  dsimp only at hw
  set dec := decodeMove w
  set fg := dec.1
  set bl := dec.2.1
  set ab := dec.2.2.1
  set targetP := dec.2.2.2
  cases hlook : lookupBlock rootPos fg with
  | none => simp [hlook] at hw
  | some sz =>
    simp only [hlook, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hw
    rcases hw with ⟨hsp, ht_match⟩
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
        (pOnlyMisere_loss ha hd hcert hnd1 hnt1 hgetp hm1)

end POnlyMisere

/-! ### 6. Exact Sharp Half-Lemma S (`SharpHalfN`) for Normal Play on `ℕ` -/

section SharpHalfN

/-- Safe splits for normal play `(a, d)` under Sharp Half-Lemma S (`cap (a - 1) d`):
at the boundary `g + 2 = d`, only the head block (`isHead = true`) may be played, and
only with `bl = .fin 0` (the minimum unused card, leaving no card below it). -/
def halfNSplits (a d : ℕ) (isHead : Bool) (fg : ℕ × ℕ) (sz : BlockSize) :
    List (BlockSize × BlockSize) :=
  if fg.2 + 2 == d then
    if isHead then
      match sz with
      | .fin m => [(.fin 0, .fin (min (m - 1) (cap (a - 1) d (fg.1 + 1) fg.2)))]
      | .highInf => [(.fin 0, .highInf)]
      | _ => []
    else []
  else
    splits (cap (a - 1) d fg.1 (fg.2 + 1)) (cap (a - 1) d (fg.1 + 1) fg.2) sz

/-- All non-suicidal block moves in `SharpHalfN` from `pos`. -/
def allHalfNMoves (a d : ℕ) : BlockPos → List BlockPos
  | [] => []
  | (fg, sz) :: rest =>
    let pos := (fg, sz) :: rest
    let headMoves := (halfNSplits a d true fg sz).map
      (fun (bl, ab) => stepBlock (a - 1) d pos fg bl ab)
    let tailMoves := rest.flatMap (fun (fg', sz') =>
      (halfNSplits a d false fg' sz').map
        (fun (bl, ab) => stepBlock (a - 1) d pos fg' bl ab))
    headMoves ++ tailMoves

/-- Check whether `fg` is the head block of `pos`. -/
def isHeadBlock (pos : BlockPos) (fg : ℕ × ℕ) : Bool :=
  match pos with
  | (p, _) :: _ => p == fg
  | [] => false

/-- Verify a single packed winning-reply witness `w` for an N-position `q` in `SharpHalfN`. -/
def checkHalfNReply (a d : ℕ) (pTable : BinTree BlockPos) (q : BlockPos) (w : ℕ) : Bool :=
  let (fg, bl, ab, targetP) := decodeMove w
  match lookupBlock q fg with
  | none => false
  | some sz =>
    (halfNSplits a d (isHeadBlock q fg) fg sz).contains (bl, ab) &&
    match pTable.get? targetP with
    | some ppos => stepBlock (a - 1) d q fg bl ab == ppos
    | none => false

def checkHalfNReplies (a d : ℕ) (pTable : BinTree BlockPos) :
    List BlockPos → List ℕ → Bool
  | [], [] => true
  | q :: qs, w :: ws =>
    checkHalfNReply a d pTable q w && checkHalfNReplies a d pTable qs ws
  | _, _ => false

def checkPNodeHalfN (a d : ℕ) (pTable : BinTree BlockPos) (pos : BlockPos) (ws : List ℕ) : Bool :=
  checkHalfNReplies a d pTable (dedupList (allHalfNMoves a d pos)) ws

def checkPTreeHalfN (a d : ℕ) (rootTable : BinTree BlockPos) :
    BinTree BlockPos → BinTree (List ℕ) → Bool
  | .empty, .empty => true
  | .node pos pl pr, .node ws wl wr =>
    checkPNodeHalfN a d rootTable pos ws &&
    checkPTreeHalfN a d rootTable pl wl &&
    checkPTreeHalfN a d rootTable pr wr
  | _, _ => false

theorem checkPTreeHalfN_get? {a d : ℕ} {rootTable t : BinTree BlockPos}
    {wt : BinTree (List ℕ)} (h : checkPTreeHalfN a d rootTable t wt = true) :
    ∀ {i : ℕ} {pos : BlockPos}, t.get? i = some pos →
      ∃ ws : List ℕ, checkPNodeHalfN a d rootTable pos ws = true := by
  induction t generalizing wt with
  | empty => intro i pos hget; simp [BinTree.get?] at hget
  | node p pl pr ihl ihr =>
    cases wt with
    | empty => simp [checkPTreeHalfN] at h
    | node ws wl wr =>
      simp only [checkPTreeHalfN, Bool.and_eq_true] at h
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

private theorem checkHalfNReplies_spec {a d : ℕ} {pTable : BinTree BlockPos}
    {qs : List BlockPos} {ws : List ℕ}
    (h : checkHalfNReplies a d pTable qs ws = true) {q : BlockPos} (hq : q ∈ qs) :
    ∃ w : ℕ, checkHalfNReply a d pTable q w = true := by
  induction qs generalizing ws with
  | nil => simp at hq
  | cons q₀ qs' ih =>
    cases ws with
    | nil => simp [checkHalfNReplies] at h
    | cons w₀ ws' =>
      simp only [checkHalfNReplies, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨w₀, h.1⟩
      · exact ih h.2 hq

section HalfNBisim

variable {α : Type*} [LinearOrder α] [LocallyFiniteOrder α] [Nonempty α] [NoMaxOrder α]

/-- Exact relational invariant for normal play `(a, d)` on any `[NoMaxOrder α]`
(such as `ℕ`) using Sharp Half-Lemma S (`cap (a - 1) d`):
- `r` has no rising `(a - 1)`-run and no falling `d`-run,
- no unused card has `decEnd r u + 1 ≥ d` (so no immediate winning move exists),
- every half-live fiber (`f + 1 < a - 1 ∧ g + 1 < d`) matches `pos` under `cap (a - 1) d`. -/
def MatchesHalfN (a d : ℕ) (r : List α) (pos : BlockPos) : Prop :=
  ¬ HasIncRun (a - 1) r ∧ ¬ HasDecRun d r ∧
  (∀ u : α, u ∉ r → decEnd r u + 1 < d) ∧
  Matches (a - 1) d r pos

omit [LocallyFiniteOrder α] in
private theorem noMax_exists_inc_term {a d : ℕ} (ha : 2 ≤ a) {s : List α}
    (hinc : HasIncRun (a - 1) s) :
    ∃ y : α, y ∉ s ∧ IsTerminal a d (s ++ [y]) := by
  rcases hinc with ⟨sub, hsub, hlen, hpw⟩
  obtain ⟨y, hy⟩ := exists_gt_all s
  refine ⟨y, fun hmem => lt_irrefl y (hy y hmem), Or.inl ?_⟩
  refine ⟨sub ++ [y], hsub.append (List.Sublist.refl [y]), by simp [hlen]; omega, ?_⟩
  rw [List.pairwise_append]
  exact ⟨hpw, List.pairwise_singleton _ _, fun x hx z hz => by
    simp only [List.mem_singleton] at hz; subst hz
    exact hy x (hsub.subset hx)⟩

omit [LocallyFiniteOrder α] [Nonempty α] [NoMaxOrder α] in
theorem matchesHalfN_not_terminal_step {a d : ℕ} (ha : 2 ≤ a) {r : List α} {pos : BlockPos}
    (hm : MatchesHalfN a d r pos) {v : α} (hv : v ∉ r) :
    ¬ IsTerminal a d (r ++ [v]) := by
  rintro (hinc | hdec)
  · rw [hasIncRun_append_singleton_iff] at hinc
    rcases hinc with hinc_r | hge
    · exact hm.1 (hasIncRun_mono_len (by omega) hinc_r)
    · rcases exists_incEnd_witness r v with ⟨sub, hsub, hlen, hpw, _⟩
      exact hm.1 (hasIncRun_mono_len (by omega) ⟨sub, hsub, hlen, hpw⟩)
  · rw [hasDecRun_append_singleton_iff] at hdec
    rcases hdec with hdec_r | hge
    · exact hm.2.1 hdec_r
    · have := hm.2.2.1 v hv; omega

/-- Forward bisimulation for `SharpHalfN` (`3 ≤ a`, `2 ≤ d`): every move `v ∉ r` from a `MatchesHalfN`
state either immediately hands the opponent a winning terminal move (`NormalWin`),
or transitions to a state `pos' ∈ allHalfNMoves a d pos` preserving `MatchesHalfN`. -/
theorem matchesHalfN_forward {a d : ℕ} (ha : 3 ≤ a) (_hd : 2 ≤ d)
    {r : List α} {pos : BlockPos} (hm : MatchesHalfN a d r pos) {v : α} (hv : v ∉ r) :
    NormalWin a d (r ++ [v]) ∨
    ∃ pos' ∈ allHalfNMoves a d pos, MatchesHalfN a d (r ++ [v]) pos' := by
  have hdec_v : decEnd r v + 1 < d := hm.2.2.1 v hv
  by_cases hf : incEnd r v + 1 < a - 1
  · -- `(f, g)` is half-live!
    let f := incEnd r v
    let g := decEnd r v
    have hv_fib : v ∈ Fiber r f g := ⟨hv, rfl, rfl⟩
    have hlook_ne : lookupBlock pos (f, g) ≠ none := by
      intro hnone
      have hsm := hm.2.2.2.2.2 f g hf hdec_v
      rw [hnone] at hsm
      cases hsm with | none hemp => rw [hemp] at hv_fib; exact hv_fib
    obtain ⟨sz, hsz⟩ := Option.ne_none_iff_exists'.mp hlook_ne
    have hmem_pos : ((f, g), sz) ∈ pos := (lookupBlock_eq_some_iff_mem hm.2.2.2.1.nodup).mp hsz
    have hsm : SizeMatches (cap (a - 1) d f g) (Fiber r f g) (some sz) := by
      rw [← hsz]; exact hm.2.2.2.2.2 f g hf hdec_v
    have hnt_inc' : ¬ HasIncRun (a - 1) (r ++ [v]) := by
      rw [hasIncRun_append_singleton_iff]; push Not; exact ⟨hm.1, by omega⟩
    have hnt_dec' : ¬ HasDecRun d (r ++ [v]) := by
      rw [hasDecRun_append_singleton_iff]; push Not; exact ⟨hm.2.1, by omega⟩
    by_cases hg_top : g + 2 = d
    · -- Boundary `g = d - 2`: any unused card `u < v` gives opponent an immediate win!
      by_cases hex : ∃ u : α, u ∉ r ++ [v] ∧ u < v
      · left
        rcases hex with ⟨u, hu, huv⟩
        refine NormalWin.term u hu (Or.inr ?_)
        rw [hasDecRun_append_singleton_iff]
        right
        rw [decEnd_append_singleton]; simp only [huv, ↓reduceIte]
        have : g + 1 ≤ max (decEnd r u) (decEnd r v + 1) := le_max_right _ _
        omega
      · right
        push Not at hex
        have hno_lt : ∀ u : α, u ∉ r ++ [v] → v < u := fun u hu =>
          lt_of_le_of_ne (hex u hu) (fun heq => hu (by simp [heq]))
        have hdec_safe : ∀ u : α, u ∉ r ++ [v] → decEnd (r ++ [v]) u + 1 < d := by
          intro u hu
          have hvu : v < u := hno_lt u hu
          rw [decEnd_append_singleton]; simp only [not_lt.mpr (le_of_lt hvu), ↓reduceIte]
          exact hm.2.2.1 u (fun h => hu (List.mem_append_left [v] h))
        -- Prove `((f, g), sz)` MUST be the head of `pos`
        cases pos with
        | nil => simp at hmem_pos
        | cons hd_b tl =>
          rcases hd_b with ⟨p₀, s₀⟩
          have hp₀_eq : p₀ = (f, g) := by
            by_contra hne
            have hmem_tl : ((f, g), sz) ∈ tl := by
              simp only [List.mem_cons] at hmem_pos
              rcases hmem_pos with heq | htl
              · exact absurd (congrArg Prod.fst heq).symm hne
              · exact htl
            have hs_all := hm.2.2.2.1
            simp only [SortedKeys, List.map_cons, List.pairwise_cons] at hs_all
            have hlt_lab : labelLt p₀ (f, g) = true :=
              hs_all.1 (f, g) (List.mem_map_of_mem hmem_tl)
            have hp₀_live := hm.2.2.2.2.1 (p₀, s₀) List.mem_cons_self
            have hp₀_look : lookupBlock ((p₀, s₀) :: tl) p₀ = some s₀ := by
              simp [lookupBlock]
            have hp₀_sm := hm.2.2.2.2.2 p₀.1 p₀.2 hp₀_live.1 hp₀_live.2
            rw [hp₀_look] at hp₀_sm
            have hp₀_ne : (Fiber r p₀.1 p₀.2).Nonempty := by
              cases hp₀_sm with
              | fin m hm1 _ hfin hcard => exact Set.nonempty_of_ncard_ne_zero (by omega)
              | lowInf _ hnb _ => obtain ⟨u, hu, _⟩ := hnb v; exact ⟨u, hu⟩
              | highInf _ _ hna => obtain ⟨u, hu, _⟩ := hna v; exact ⟨u, hu⟩
              | bothInf _ _ hna => obtain ⟨u, hu, _⟩ := hna v; exact ⟨u, hu⟩
            rcases hp₀_ne with ⟨u, hu_fib⟩
            have hord : p₀.1 ≤ f ∧ g ≤ p₀.2 := by
              simp only [labelLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
                beq_iff_eq] at hlt_lab
              rcases hlt_lab with h1 | ⟨h1, h2⟩
              · have huv : u < v := by
                  by_contra hge
                  have hvu : v ≤ u := not_lt.mp hge
                  have := incEnd_mono_card (r := r) hvu
                  rw [hv_fib.2.1, hu_fib.2.1] at this; omega
                exact (fiber_lt_iff hu_fib hv_fib hne).mp huv
              · omega
            have huv : u < v := fiber_order_of_ne hu_fib hv_fib hne hord.1 hord.2
            have hu_not : u ∉ r ++ [v] := by
              simp only [List.mem_append, List.mem_singleton, not_or]
              exact ⟨hu_fib.1, ne_of_lt huv⟩
            exact lt_asymm huv (hno_lt u hu_not)
          subst hp₀_eq
          have hs₀_eq : s₀ = sz := by
            simp only [lookupBlock, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsz
            exact hsz
          subst hs₀_eq
          have hemp_lt : {u ∈ Fiber r f g | u < v} = ∅ := by
            ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hu huv
            have hu_not : u ∉ r ++ [v] := by
              simp only [List.mem_append, List.mem_singleton, not_or]
              exact ⟨hu.1, ne_of_lt huv⟩
            exact lt_asymm huv (hno_lt u hu_not)
          have hbl0 : 1 ≤ cap (a - 1) d f (g + 1) →
              SizeMatches (cap (a - 1) d f (g + 1)) {u ∈ Fiber r f g | u < v}
                (capSize (cap (a - 1) d f (g + 1)) (.fin 0)) := by
            intro hc; rw [cap_dead (by omega)] at hc; omega
          have hrec : cap (a - 1) d f g = cap (a - 1) d (f + 1) g + 1 := by
            rw [cap_recurrence hf hdec_v, cap_dead (a := a - 1) (d := d) (f := f) (g := g + 1) (by omega)]
          cases hsm with
          | fin m hm1 hmc hfin hcard =>
            set cR := cap (a - 1) d (f + 1) g
            have hsum := finite_split_card hfin hv_fib
            rw [hemp_lt, Set.ncard_empty] at hsum
            have hfin_gt : {u ∈ Fiber r f g | v < u}.Finite := hfin.subset (fun _ hx => hx.1)
            have hmin_eq : min {u ∈ Fiber r f g | v < u}.ncard cR = min (m - 1) cR := by omega
            have hab : 1 ≤ cR →
                SizeMatches cR {u ∈ Fiber r f g | v < u}
                  (capSize cR (.fin (min (m - 1) cR))) := by
              intro hcR
              rw [← hmin_eq]
              exact sizeMatches_cap_fin hfin_gt hcR
            refine ⟨stepBlock (a - 1) d (((f, g), .fin m) :: tl) (f, g) (.fin 0)
                (.fin (min (m - 1) cR)), ?_, hnt_inc', hnt_dec', hdec_safe,
                matches_stepBlock hm.2.2.2 hv_fib hbl0 hab⟩
            simp [allHalfNMoves, halfNSplits, hg_top, cR]
          | lowInf _ hnb _ =>
            obtain ⟨u, hu_fib, huv⟩ := hnb v
            have hu_not : u ∉ r ++ [v] := by
              simp only [List.mem_append, List.mem_singleton, not_or]
              exact ⟨hu_fib.1, ne_of_lt huv⟩
            exact (lt_asymm huv (hno_lt u hu_not)).elim
          | bothInf _ hnb _ =>
            obtain ⟨u, hu_fib, huv⟩ := hnb v
            have hu_not : u ∉ r ++ [v] := by
              simp only [List.mem_append, List.mem_singleton, not_or]
              exact ⟨hu_fib.1, ne_of_lt huv⟩
            exact (lt_asymm huv (hno_lt u hu_not)).elim
          | highInf _ _ hna =>
            set cR := cap (a - 1) d (f + 1) g
            have hab : 1 ≤ cR →
                SizeMatches cR {u ∈ Fiber r f g | v < u} (capSize cR .highInf) := by
              intro hcR
              have hc0 : (cR == 0) = false := beq_false_of_ne (by omega)
              simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
              refine SizeMatches.highInf hcR ⟨v, fun _ hu => le_of_lt hu.2⟩ ?_
              intro B
              obtain ⟨x, hxS, hxB⟩ := hna (max B v)
              exact ⟨x, ⟨hxS, lt_of_le_of_lt (le_max_right _ _) hxB⟩,
                lt_of_le_of_lt (le_max_left _ _) hxB⟩
            refine ⟨stepBlock (a - 1) d (((f, g), .highInf) :: tl) (f, g) (.fin 0) .highInf,
              ?_, hnt_inc', hnt_dec', hdec_safe, matches_stepBlock hm.2.2.2 hv_fib hbl0 hab⟩
            simp [allHalfNMoves, halfNSplits, hg_top]
    · -- Interior `g + 2 < d`: every split preserves `decEnd < d - 1`!
      right
      have hdec_safe : ∀ u : α, u ∉ r ++ [v] → decEnd (r ++ [v]) u + 1 < d := by
        intro u hu
        rw [decEnd_append_singleton]
        have hu_r : u ∉ r := fun h => hu (List.mem_append_left [v] h)
        have hdu := hm.2.2.1 u hu_r
        split_ifs <;> omega
      have hrec : cap (a - 1) d f g = cap (a - 1) d f (g + 1) + cap (a - 1) d (f + 1) g + 1 := by
        dsimp only [f, g]
        rw [cap_recurrence hf hdec_v]; omega
      rw [hrec] at hsm
      obtain ⟨⟨bl, ab⟩, hsp, hbl, hab⟩ := hsm.split_of_mem hv_fib
      refine ⟨stepBlock (a - 1) d pos (f, g) bl ab, ?_,
        hnt_inc', hnt_dec', hdec_safe, matches_stepBlock hm.2.2.2 hv_fib hbl hab⟩
      cases pos with
      | nil => simp at hmem_pos
      | cons hd_b tl =>
        rcases hd_b with ⟨p₀, s₀⟩
        simp only [allHalfNMoves, List.mem_append, List.mem_map, List.mem_flatMap]
        simp only [List.mem_cons] at hmem_pos
        have hne_g : (g + 2 == d) = false := beq_false_of_ne (by omega)
        rcases hmem_pos with heq | htl
        · rcases Prod.mk.inj heq with ⟨hp, hs⟩
          subst hp; subst hs
          left
          refine ⟨(bl, ab), ?_, rfl⟩
          simp [halfNSplits, hne_g, hsp]
        · right
          refine ⟨((f, g), sz), htl, (bl, ab), ?_, rfl⟩
          simp [halfNSplits, hne_g, hsp]
  · -- `incEnd r v + 1 ≥ a - 1`: creates rising `(a - 1)`-run → opponent wins via `exists_gt_all`!
    left
    have hinc' : HasIncRun (a - 1) (r ++ [v]) :=
      (hasIncRun_append_singleton_iff (a - 1) r v).mpr (Or.inr (by omega))
    obtain ⟨y, hy, hty⟩ := noMax_exists_inc_term (d := d) (by omega) hinc'
    exact NormalWin.term y hy hty

omit [NoMaxOrder α] in
/-- Backward bisimulation for `SharpHalfN` (`3 ≤ a`, `2 ≤ d`) from a `MatchesHalfN` state: any split
`(bl, ab)` in `halfNSplits` of a block present in `pos` at label `fg` is realized by a concrete card
`v ∉ r` that does not terminate immediately and preserves `MatchesHalfN`. -/
theorem matchesHalfN_backward {a d : ℕ} (ha : 3 ≤ a) (_hd : 2 ≤ d)
    {r : List α} {pos : BlockPos} (hm : MatchesHalfN a d r pos)
    {fg : ℕ × ℕ} {sz bl ab : BlockSize}
    (hlook : lookupBlock pos fg = some sz)
    (hsp : (bl, ab) ∈ halfNSplits a d (isHeadBlock pos fg) fg sz) :
    ∃ v : α, v ∉ r ∧ ¬ IsTerminal a d (r ++ [v]) ∧
      MatchesHalfN a d (r ++ [v]) (stepBlock (a - 1) d pos fg bl ab) := by
  have hmem_pos : (fg, sz) ∈ pos := (lookupBlock_eq_some_iff_mem hm.2.2.2.1.nodup).mp hlook
  have hlive : fg.1 + 1 < a - 1 ∧ fg.2 + 1 < d := hm.2.2.2.2.1 (fg, sz) hmem_pos
  have hsm : SizeMatches (cap (a - 1) d fg.1 fg.2) (Fiber r fg.1 fg.2) (some sz) := by
    rw [← hlook]; exact hm.2.2.2.2.2 fg.1 fg.2 hlive.1 hlive.2
  have hnt_mis : ¬ IsTerminal (a - 1) d r := by
    rintro (h1 | h2)
    · exact hm.1 h1
    · exact hm.2.1 h2
  by_cases hg_top : fg.2 + 2 = d
  · -- Boundary `fg.2 = d - 2`: pick minimum of `Fiber r fg.1 fg.2`!
    have hbeq_g : (fg.2 + 2 == d) = true := beq_iff_eq.mpr hg_top
    simp only [halfNSplits, hbeq_g, ↓reduceIte] at hsp
    have hhead : isHeadBlock pos fg = true := by
      by_contra hnot
      have hf' : isHeadBlock pos fg = false := by cases h' : isHeadBlock pos fg <;> simp_all
      rw [hf'] at hsp; simp at hsp
    simp only [hhead, ↓reduceIte] at hsp
    have hbl0 : 1 ≤ cap (a - 1) d fg.1 (fg.2 + 1) →
        ∀ v, SizeMatches (cap (a - 1) d fg.1 (fg.2 + 1)) {u ∈ Fiber r fg.1 fg.2 | u < v}
          (capSize (cap (a - 1) d fg.1 (fg.2 + 1)) (.fin 0)) := by
      intro hc _; rw [cap_dead (by omega)] at hc; omega
    have hno_below : ∀ v ∈ Fiber r fg.1 fg.2, {u ∈ Fiber r fg.1 fg.2 | u < v} = ∅ →
        ∀ u : α, u ∉ r ++ [v] → v < u := by
      intro v hv hemp u hu
      have hu_r : u ∉ r := fun h => hu (List.mem_append_left [v] h)
      have huv_ne : u ≠ v := fun h => hu (List.mem_append_right r (by simp [h]))
      by_contra hle
      have huv : u < v := lt_of_le_of_ne (le_of_not_gt hle) huv_ne
      have hfu : incEnd r u ≤ fg.1 := by
        have := incEnd_mono_card (r := r) (le_of_lt huv)
        rw [hv.2.1] at this; exact this
      have hgu : decEnd r u + 1 < d := hm.2.2.1 u hu_r
      have hu_fib : u ∈ Fiber r (incEnd r u) (decEnd r u) := ⟨hu_r, rfl, rfl⟩
      by_cases heq : (incEnd r u, decEnd r u) = fg
      · rcases Prod.mk.inj heq with ⟨rf, rg⟩
        have : u ∈ {w ∈ Fiber r fg.1 fg.2 | w < v} := ⟨⟨hu_r, rf, rg⟩, huv⟩
        rw [hemp] at this; exact this
      · have hlook_u : lookupBlock pos (incEnd r u, decEnd r u) ≠ none := by
          intro hnone
          have hsm_u := hm.2.2.2.2.2 (incEnd r u) (decEnd r u) (by omega) hgu
          rw [hnone] at hsm_u
          cases hsm_u with | none he => rw [he] at hu_fib; exact hu_fib
        obtain ⟨su, hsu⟩ := Option.ne_none_iff_exists'.mp hlook_u
        have hmem_u : ((incEnd r u, decEnd r u), su) ∈ pos :=
          (lookupBlock_eq_some_iff_mem hm.2.2.2.1.nodup).mp hsu
        cases pos with
        | nil => simp at hmem_u
        | cons hd_b tl =>
          rcases hd_b with ⟨p₀, s₀⟩
          simp only [isHeadBlock, beq_iff_eq] at hhead
          subst hhead
          have hs_all := hm.2.2.2.1
          simp only [SortedKeys, List.map_cons, List.pairwise_cons] at hs_all
          simp only [List.mem_cons] at hmem_u
          rcases hmem_u with heq' | htl
          · exact heq (congrArg Prod.fst heq')
          · have hlt_lab := hs_all.1 (incEnd r u, decEnd r u) (List.mem_map_of_mem htl)
            have hord := (fiber_lt_iff hu_fib hv heq).mp huv
            simp only [labelLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq] at hlt_lab
            omega
    have hrec : cap (a - 1) d fg.1 fg.2 = cap (a - 1) d (fg.1 + 1) fg.2 + 1 := by
      rw [cap_recurrence hlive.1 hlive.2, cap_dead (a := a - 1) (d := d) (f := fg.1) (g := fg.2 + 1) (by omega)]
    cases hsm with
    | fin m hm1 hmc hfin hcard =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl⟩
      obtain ⟨v, hv_fib, hlt_card, hgt_card⟩ := exists_ith_of_finite hfin (i := 0) (by omega)
      have hemp : {u ∈ Fiber r fg.1 fg.2 | u < v} = ∅ :=
        (Set.ncard_eq_zero (hfin.subset (fun _ hx => hx.1))).mp hlt_card
      have hfin_gt : {u ∈ Fiber r fg.1 fg.2 | v < u}.Finite := hfin.subset (fun _ hx => hx.1)
      set cR := cap (a - 1) d (fg.1 + 1) fg.2
      have hmin_eq : min {u ∈ Fiber r fg.1 fg.2 | v < u}.ncard cR = min (m - 1) cR := by omega
      have hab : 1 ≤ cR →
          SizeMatches cR {u ∈ Fiber r fg.1 fg.2 | v < u}
            (capSize cR (.fin (min (m - 1) cR))) := by
        intro hcR; rw [← hmin_eq]; exact sizeMatches_cap_fin hfin_gt hcR
      refine ⟨v, hv_fib.1, matchesHalfN_not_terminal_step (by omega) hm hv_fib.1,
        ?_, ?_, ?_, matches_stepBlock hm.2.2.2 hv_fib (hbl0 · v) hab⟩
      · rw [hasIncRun_append_singleton_iff, hv_fib.2.1]; push Not; exact ⟨hm.1, by omega⟩
      · rw [hasDecRun_append_singleton_iff, hv_fib.2.2]; push Not; exact ⟨hm.2.1, by omega⟩
      · intro u hu
        have hvu := hno_below v hv_fib hemp u hu
        rw [decEnd_append_singleton]; simp only [not_lt.mpr (le_of_lt hvu), ↓reduceIte]
        exact hm.2.2.1 u (fun h => hu (List.mem_append_left [v] h))
    | highInf _ hbb hna =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl⟩
      obtain ⟨v, hv_fib, hfin_lt, hcard_lt⟩ := exists_kth_smallest_of_highInf hbb hna 0
      have hemp : {u ∈ Fiber r fg.1 fg.2 | u < v} = ∅ := (Set.ncard_eq_zero hfin_lt).mp hcard_lt
      set cR := cap (a - 1) d (fg.1 + 1) fg.2
      have hab : 1 ≤ cR →
          SizeMatches cR {u ∈ Fiber r fg.1 fg.2 | v < u} (capSize cR .highInf) := by
        intro hcR
        have hc0 : (cR == 0) = false := beq_false_of_ne (by omega)
        simp only [capSize, hc0, Bool.false_eq_true, ↓reduceIte]
        refine SizeMatches.highInf hcR ⟨v, fun _ hu => le_of_lt hu.2⟩ ?_
        intro B
        obtain ⟨x, hxS, hxB⟩ := hna (max B v)
        exact ⟨x, ⟨hxS, lt_of_le_of_lt (le_max_right _ _) hxB⟩,
          lt_of_le_of_lt (le_max_left _ _) hxB⟩
      refine ⟨v, hv_fib.1, matchesHalfN_not_terminal_step (by omega) hm hv_fib.1,
        ?_, ?_, ?_, matches_stepBlock hm.2.2.2 hv_fib (hbl0 · v) hab⟩
      · rw [hasIncRun_append_singleton_iff, hv_fib.2.1]; push Not; exact ⟨hm.1, by omega⟩
      · rw [hasDecRun_append_singleton_iff, hv_fib.2.2]; push Not; exact ⟨hm.2.1, by omega⟩
      · intro u hu
        have hvu := hno_below v hv_fib hemp u hu
        rw [decEnd_append_singleton]; simp only [not_lt.mpr (le_of_lt hvu), ↓reduceIte]
        exact hm.2.2.1 u (fun h => hu (List.mem_append_left [v] h))
    | lowInf _ _ _ => simp at hsp
    | bothInf _ _ _ => simp at hsp
  · -- Interior `fg.2 + 2 < d`: reuse `SizeMatches.exists_split`!
    have hbeq_g : (fg.2 + 2 == d) = false := beq_false_of_ne hg_top
    simp only [halfNSplits, hbeq_g, Bool.false_eq_true, ↓reduceIte] at hsp
    have hrec : cap (a - 1) d fg.1 fg.2 =
        cap (a - 1) d fg.1 (fg.2 + 1) + cap (a - 1) d (fg.1 + 1) fg.2 + 1 := by
      rw [cap_recurrence hlive.1 hlive.2]; omega
    rw [hrec] at hsm
    obtain ⟨v, hv_fib, hbl, hab⟩ := hsm.exists_split hsp
    refine ⟨v, hv_fib.1, matchesHalfN_not_terminal_step (by omega) hm hv_fib.1,
      ?_, ?_, ?_, matches_stepBlock hm.2.2.2 hv_fib hbl hab⟩
    · rw [hasIncRun_append_singleton_iff, hv_fib.2.1]; push Not; exact ⟨hm.1, by omega⟩
    · rw [hasDecRun_append_singleton_iff, hv_fib.2.2]; push Not; exact ⟨hm.2.1, by omega⟩
    · intro u hu
      rw [decEnd_append_singleton, hv_fib.2.2]
      have hdu := hm.2.2.1 u (fun h => hu (List.mem_append_left [v] h))
      split_ifs <;> omega

/-- Pure-kernel soundness of a sharded `P`-only `SharpHalfN` certificate for normal play
`(a, d)` (`3 ≤ a`, `2 ≤ d`) on any nonempty locally finite order with no maximum (in particular `ℕ`). -/
theorem pOnlyHalfN_sound {a d : ℕ} (ha : 3 ≤ a) (hd : 2 ≤ d)
    {pTable : BinTree BlockPos}
    (hall : ∀ i pos, pTable.get? i = some pos →
      ∃ ws, checkPNodeHalfN a d pTable pos ws = true) :
    ∀ n : ℕ, ∀ r : List α, r.Nodup →
      (a - 2) * (d - 1) + 1 - r.length ≤ n →
      ∀ i pos, pTable.get? i = some pos → MatchesHalfN a d r pos → NormalLoss a d r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hnd hlen i pos hget hm
    obtain ⟨ws, hws⟩ := hall i pos hget
    obtain ⟨x₀, hx₀gt⟩ := exists_gt_all r
    have hx₀ : x₀ ∉ r := fun h => lt_irrefl x₀ (hx₀gt x₀ h)
    refine NormalLoss.mk ⟨x₀, hx₀⟩
      (fun v hv => matchesHalfN_not_terminal_step (by omega) hm hv) (fun v hv => ?_)
    rcases matchesHalfN_forward ha hd hm hv with hwin | ⟨q, hq_mem, hm1⟩
    · exact hwin
    · have hq_dedup : q ∈ dedupList (allHalfNMoves a d pos) := mem_dedupList hq_mem
      obtain ⟨w, hw⟩ := checkHalfNReplies_spec hws hq_dedup
      unfold checkHalfNReply at hw
      dsimp only at hw
      set dec := decodeMove w
      set fg := dec.1
      set bl := dec.2.1
      set ab := dec.2.2.1
      set targetP := dec.2.2.2
      cases hlook : lookupBlock q fg with
      | none => simp [hlook] at hw
      | some sz =>
        simp only [hlook, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hw
        rcases hw with ⟨hsp, ht_match⟩
        cases hgetp : pTable.get? targetP with
        | none => simp [hgetp] at ht_match
        | some ppos =>
          simp only [hgetp, beq_iff_eq] at ht_match
          obtain ⟨u, hu, hnt2, hm2⟩ := matchesHalfN_backward ha hd hm1 hlook hsp
          rw [ht_match] at hm2
          have hnd1 : (r ++ [v]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnd, List.nodup_singleton v, fun y hy z hz => by
              simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
          have hnd2 : ((r ++ [v]) ++ [u]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnd1, List.nodup_singleton u, fun y hy z hz => by
              simp only [List.mem_singleton] at hz; subst hz; exact fun h => hu (h ▸ hy)⟩
          have hnt_mis2 : ¬ IsTerminal (a - 1) d ((r ++ [v]) ++ [u]) := by
            rintro (h1 | h2)
            · exact hm2.1 h1
            · exact hm2.2.1 h2
          have hlen2 : ((r ++ [v]) ++ [u]).length ≤ (a - 2) * (d - 1) := by
            by_contra hgt
            have hgt' : ((a - 1) - 1) * (d - 1) < ((r ++ [v]) ++ [u]).length := by
              have h1 : a - 1 - 1 = a - 2 := by omega
              rw [h1]; omega
            exact hnt_mis2 (erdos_szekeres_run (by omega) (by omega) hnd2 hgt')
          have hlt_n : (a - 2) * (d - 1) + 1 - ((r ++ [v]) ++ [u]).length < n := by
            simp only [List.length_append, List.length_singleton] at hlen2 hlen ⊢
            omega
          exact NormalWin.step u hu hnt2
            (ih _ hlt_n ((r ++ [v]) ++ [u]) hnd2 le_rfl targetP ppos hgetp hm2)

theorem pOnlyHalfN_loss {a d : ℕ} (ha : 3 ≤ a) (hd : 2 ≤ d)
    {pTable : BinTree BlockPos} {wTree : BinTree (List ℕ)}
    (hcert : checkPTreeHalfN a d pTable pTable wTree = true)
    {r : List α} (hnd : r.Nodup) {idx : ℕ} {pos : BlockPos}
    (hget : pTable.get? idx = some pos) (hm : MatchesHalfN a d r pos) :
    NormalLoss a d r :=
  pOnlyHalfN_sound ha hd (fun _ _ hg => checkPTreeHalfN_get? hcert hg)
    ((a - 2) * (d - 1) + 1 - r.length) r hnd le_rfl idx pos hget hm

theorem pOnlyHalfN_win {a d : ℕ} (ha : 3 ≤ a) (hd : 2 ≤ d)
    {pTable : BinTree BlockPos} {wTree : BinTree (List ℕ)}
    (hcert : checkPTreeHalfN a d pTable pTable wTree = true)
    {r : List α} (hnd : r.Nodup) {rootPos : BlockPos} (hm : MatchesHalfN a d r rootPos)
    {w : ℕ} (hw : checkHalfNReply a d pTable rootPos w = true) :
    NormalWin a d r := by
  unfold checkHalfNReply at hw
  dsimp only at hw
  set dec := decodeMove w
  set fg := dec.1
  set bl := dec.2.1
  set ab := dec.2.2.1
  set targetP := dec.2.2.2
  cases hlook : lookupBlock rootPos fg with
  | none => simp [hlook] at hw
  | some sz =>
    simp only [hlook, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hw
    rcases hw with ⟨hsp, ht_match⟩
    cases hgetp : pTable.get? targetP with
    | none => simp [hgetp] at ht_match
    | some ppos =>
      simp only [hgetp, beq_iff_eq] at ht_match
      obtain ⟨v, hv, hnt1, hm1⟩ := matchesHalfN_backward ha hd hm hlook hsp
      rw [ht_match] at hm1
      have hnd1 : (r ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton v, fun y hy z hz => by
          simp only [List.mem_singleton] at hz; subst hz; exact fun h => hv (h ▸ hy)⟩
      exact NormalWin.step v hv hnt1 (pOnlyHalfN_loss ha hd hcert hnd1 hgetp hm1)

end HalfNBisim

/-- Empty-row realization of `MatchesHalfN` on `ℕ` (`3 ≤ a`, `2 ≤ d`). -/
theorem matchesHalfN_nil_nat {a d : ℕ} (ha : 3 ≤ a) (hd : 2 ≤ d) :
    MatchesHalfN a d ([] : List ℕ) [((0, 0), .highInf)] := by
  refine ⟨not_hasIncRun_nil (by omega), not_hasDecRun_nil (by omega), ?_,
    matches_nil_nat (a := a - 1) (d := d) (by omega) hd⟩
  intro u _; rw [decEnd_nil]; omega

end SharpHalfN

end RunGameZ
