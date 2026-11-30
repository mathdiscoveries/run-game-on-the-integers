/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertSecondMoves64Table
public import RunGameZ.CertSecondMoves64Shard0
public import RunGameZ.CertSecondMoves64Shard1
public import RunGameZ.CertSecondMoves64Shard2
public import RunGameZ.CertSecondMoves64Shard3
public import RunGameZ.CertMisere74Z

@[expose] public section

namespace RunGameZ

open BS

def pSM64WTree : BinTree (List ℕ) :=
  .node [1551892990,1417676286,3963879424,2621702144,18325176320,18321504772,1544288768,1690305534,3300917758,5108925440,7994607104,7994607104,7994607104,7994607104,7994607104,7994607104]
    (.node [18325178368,18325178368,18325178368,18325178368,18325178368,7860389376,5108925440,5369494016,15435823616,18321504768,9873393150,10678699006,9604956670,12759073278,11215569406,6450840062,10007609854,7390364158,14772339198,16584278526] pSM64WLL pSM64WLR)
    (.node [18325178368,18325178368,18325178368,18325178368,18325178368,7860389376,7994607104,5444469760,8120957440,8859154944,18321504768,10678699006,9604956670,12759073278,11215569406,6450840062,10007609854,7390364158,14772339198,16584278526] pSM64WRL pSM64WRR)

theorem pSM64_valid : checkPTreeMisere 6 4 pSM64Table pSM64Table pSM64WTree = true :=
  checkPTreeMisere_node4 (by rfl) (by rfl) (by rfl) pSM64Shard0_valid pSM64Shard1_valid pSM64Shard2_valid pSM64Shard3_valid

theorem misere_7_4_Z_no_winning_reply (x : ℤ) (hx : x ≠ 0) :
    MisereWin 7 4 ([0, x] : List ℤ) :=
  misere_no_winning_reply_of_win (by omega) (by omega) misere_7_4_Z_first_wins x hx

theorem openSM64_neg_0 : checkMisereReply 6 4 pSM64Table [((0,2),L),((1,0),H)] 4195326 = true := by rfl
theorem openSM64_pos_0 : checkMisereReply 6 4 pSM64Table [((0,1),L),((2,0),H)] 522753 = true := by rfl
theorem openSM64_neg_1 : checkMisereReply 6 4 pSM64Table [((0,2),L),((1,1),F 1),((1,0),H)] 4194814 = true := by rfl
theorem openSM64_pos_1 : checkMisereReply 6 4 pSM64Table [((0,1),L),((1,1),F 1),((2,0),H)] 522752 = true := by rfl
theorem openSM64_neg_2 : checkMisereReply 6 4 pSM64Table [((0,2),L),((1,1),F 2),((1,0),H)] 17116955134 = true := by rfl
theorem openSM64_pos_2 : checkMisereReply 6 4 pSM64Table [((0,1),L),((1,1),F 2),((2,0),H)] 17113283072 = true := by rfl
theorem openSM64_neg_3 : checkMisereReply 6 4 pSM64Table [((0,2),L),((1,1),F 3),((1,0),H)] 10406068734 = true := by rfl
theorem openSM64_pos_3 : checkMisereReply 6 4 pSM64Table [((0,1),L),((1,1),F 3),((2,0),H)] 10402396672 = true := by rfl
theorem openSM64_neg_4 : checkMisereReply 6 4 pSM64Table [((0,2),L),((1,1),F 4),((1,0),H)] 4970250750 = true := by rfl
theorem openSM64_pos_4 : checkMisereReply 6 4 pSM64Table [((0,1),L),((1,1),F 4),((2,0),H)] 4966578688 = true := by rfl

private theorem not_isTerminal_two_64 (x : ℤ) : ¬ IsTerminal 6 4 ([0, x] : List ℤ) := by
  rintro (⟨sub, hsub, hlen, _⟩ | ⟨sub, hsub, hlen, _⟩) <;> · have := hsub.length_le; simp at this; omega

theorem misere_6_4_Z_winning_replies (x : ℤ) (hx : x ≠ 0) :
    ((x ≤ -6 ∨ 6 ≤ x) → MisereLoss 6 4 ([0, x] : List ℤ)) ∧
    (¬ (x ≤ -6 ∨ 6 ≤ x) → MisereWin 6 4 ([0, x] : List ℤ)) := by
  have hc : cap 6 4 1 1 = 14 := by decide
  have hnd : ([0, x] : List ℤ).Nodup := by simp [hx.symm]
  constructor
  · rintro (hneg6 | hpos6)
    · have hm := matches_two_int_neg (a := 6) (d := 4) (by omega) (by omega) (by omega : x < 0)
      rw [hc] at hm
      have hcases : min (-x - 1).toNat 14 = 5 ∨ min (-x - 1).toNat 14 = 6 ∨ min (-x - 1).toNat 14 = 7 ∨ min (-x - 1).toNat 14 = 8 ∨ min (-x - 1).toNat 14 = 9 ∨ min (-x - 1).toNat 14 = 10 ∨ min (-x - 1).toNat 14 = 11 ∨ min (-x - 1).toNat 14 = 12 ∨ min (-x - 1).toNat 14 = 13 ∨ min (-x - 1).toNat 14 = 14 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 1) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 2) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 3) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 4) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 5) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 6) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 7) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 8) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 9) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 10) rfl hm
    · have hm := matches_two_int_pos (a := 6) (d := 4) (by omega) (by omega) (by omega : 0 < x)
      rw [hc] at hm
      have hcases : min (x - 1).toNat 14 = 5 ∨ min (x - 1).toNat 14 = 6 ∨ min (x - 1).toNat 14 = 7 ∨ min (x - 1).toNat 14 = 8 ∨ min (x - 1).toNat 14 = 9 ∨ min (x - 1).toNat 14 = 10 ∨ min (x - 1).toNat 14 = 11 ∨ min (x - 1).toNat 14 = 12 ∨ min (x - 1).toNat 14 = 13 ∨ min (x - 1).toNat 14 = 14 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 11) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 12) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 13) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 14) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 15) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 16) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 17) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 18) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 19) rfl hm
      · rw [h] at hm; exact pOnlyMisere_loss (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) (idx := 20) rfl hm
  · intro hmid
    by_cases hneg : x < 0
    · have hm := matches_two_int_neg (a := 6) (d := 4) (by omega) (by omega) hneg
      rw [hc] at hm
      have hcases : min (-x - 1).toNat 14 = 0 ∨ min (-x - 1).toNat 14 = 1 ∨ min (-x - 1).toNat 14 = 2 ∨ min (-x - 1).toNat 14 = 3 ∨ min (-x - 1).toNat 14 = 4 := by omega
      rcases hcases with h | h | h | h | h
      · rw [h] at hm; exact pOnlyMisere_win (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) hm openSM64_neg_0
      · rw [h] at hm; exact pOnlyMisere_win (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) hm openSM64_neg_1
      · rw [h] at hm; exact pOnlyMisere_win (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) hm openSM64_neg_2
      · rw [h] at hm; exact pOnlyMisere_win (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) hm openSM64_neg_3
      · rw [h] at hm; exact pOnlyMisere_win (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) hm openSM64_neg_4
    · have hm := matches_two_int_pos (a := 6) (d := 4) (by omega) (by omega) (by omega : 0 < x)
      rw [hc] at hm
      have hcases : min (x - 1).toNat 14 = 0 ∨ min (x - 1).toNat 14 = 1 ∨ min (x - 1).toNat 14 = 2 ∨ min (x - 1).toNat 14 = 3 ∨ min (x - 1).toNat 14 = 4 := by omega
      rcases hcases with h | h | h | h | h
      · rw [h] at hm; exact pOnlyMisere_win (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) hm openSM64_pos_0
      · rw [h] at hm; exact pOnlyMisere_win (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) hm openSM64_pos_1
      · rw [h] at hm; exact pOnlyMisere_win (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) hm openSM64_pos_2
      · rw [h] at hm; exact pOnlyMisere_win (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) hm openSM64_pos_3
      · rw [h] at hm; exact pOnlyMisere_win (α := ℤ) (by omega) (by omega) pSM64_valid hnd (not_isTerminal_two_64 x) hm openSM64_pos_4

end RunGameZ
