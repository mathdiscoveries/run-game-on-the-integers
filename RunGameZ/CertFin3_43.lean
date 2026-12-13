/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.FiniteTable3Val

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_43Table : BinTree Fin3State :=
  (.node (false,[((0,0),5)])
  (.node (false,[((0,1),2),((1,0),3)])
  (.node (false,[((0,1),2),((1,0),5)])
  (.node (false,[((0,1),7),((1,0),3)])
  (.node (true,[((1,1),1),((2,0),2)])
  (.node (true,[((1,1),2),((2,0),5)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),1),((2,0),5)]) .empty .empty))
  (.node (true,[((1,1),1),((1,0),1)])
  (.node (true,[((1,1),1),((2,0),3)]) .empty .empty)
  (.node (true,[((1,1),1),((2,0),5)]) .empty .empty)))
  (.node (false,[((0,1),2),((1,0),7)])
  (.node (false,[((0,1),1),((2,0),2)])
  (.node (false,[((1,1),1),((2,0),4)])
  (.node (true,[((1,1),4),((2,0),3)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),2),((2,0),3)]) .empty .empty))
  (.node (true,[((1,1),1),((2,0),1)])
  (.node (false,[((1,1),5),((2,0),1)]) .empty .empty)
  (.node (true,[((1,1),3),((2,0),3)]) .empty .empty))))
  (.node (false,[((0,1),2),((1,0),4)])
  (.node (false,[((0,1),2),((1,0),6)])
  (.node (false,[((1,1),1),((2,0),2)])
  (.node (true,[((1,1),2),((2,0),1)])
  (.node (true,[((1,1),3),((2,0),4)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),1),((2,0),4)]) .empty .empty))
  (.node (true,[])
  (.node (true,[((1,1),3),((2,0),1)]) .empty .empty)
  (.node (true,[((1,1),2),((2,0),4)]) .empty .empty)))
  (.node (false,[((0,1),2),((1,0),8)])
  (.node (true,[((1,0),2)])
  (.node (true,[((1,1),2),((2,0),2)]) .empty .empty)
  (.node (true,[((1,1),5),((2,0),1)]) .empty .empty))
  (.node (false,[((1,1),1),((2,0),3)])
  (.node (true,[((1,1),3),((2,0),2)]) .empty .empty)
  (.node (false,[((1,1),5),((2,0),2)]) .empty .empty)))))
def pF3_43WTree : BinTree (List ℕ) :=
  (.node [541065730,608174082,671351296,738460161,805569024]
  (.node [541065218,876610049,537133057,872677888,809763328]
  (.node [1145044996,1212154882,1141112833,1275331072,1208222208,1342439936,809763328]
  (.node [2017460226,1749025281,1749025281,1480589314,1212153858,1010827266,876610049,2013528069,1409548293,809763328]
  (.node [813694977,809762816,813957120]
  (.node [813957120,813694977,809763328,813957120,813957121,813957121] .empty .empty)
  .empty)
  (.node [813694977,809762816,813957120,813957121,813957121,813957121] .empty .empty))
  (.node [813694976,809762816]
  (.node [813694977,809762816,813957120,813957121] .empty .empty)
  (.node [813694977,809762816,813957120,813957121,813957121] .empty .empty)))
  (.node [1547698181,1749027329,1543766017,1812201984,1879310848,1946419712,2013528065,1409548289,809763328]
  (.node [813694977,805568512,813957120]
  (.node [813694977,809762816,813957120,813957121,813957121]
  (.node [813957121,813957121,813957120,813694977,809763328,813957120,813957121] .empty .empty)
  .empty)
  (.node [813957120,813694977,809763328,813957120,813957121] .empty .empty))
  (.node [813694976,809762816]
  (.node [813957121,813957121,813957121,813957120,813694976,809763328] .empty .empty)
  (.node [813957121,813957120,813694977,809763328,813957120,813957121] .empty .empty))))
  (.node [943718403,1010827778,939786241,1006895616,1074004480,809763328]
  (.node [1413482497,1480590850,1543766017,1610875392,1677984256,1476657664,1409548289,809763328]
  (.node [813694977,809762816,813957120]
  (.node [813957120,813694976,809763328]
  (.node [813957121,813957120,813694977,809763328,813957120,813957121,813957121] .empty .empty)
  .empty)
  (.node [813694977,809762816,813957120,813957121,813957121] .empty .empty))
  (.node []
  (.node [813957121,813957120,813694976,809763328] .empty .empty)
  (.node [813957120,813694977,809763328,813957120,813957121,813957121] .empty .empty)))
  (.node [1547698181,1816134149,1543766017,1812201984,2080637440,2147746304,2214855168,2013528065,1409548289,809763328]
  (.node [813694976,809762816]
  (.node [813957120,813694977,809763328,813957120] .empty .empty)
  (.node [813957121,813957121,813957120,813694976,809763328] .empty .empty))
  (.node [813694977,809762816,813957120,813957121]
  (.node [813957121,813957120,813694977,809763328,813957120] .empty .empty)
  (.node [813957121,813957121,813957121,813957120,813694977,809763328,813957120] .empty .empty)))))
set_option maxHeartbeats 16000000 in
theorem pF3_43_valid : checkPTreeFin3 4 3 pF3_43Table pF3_43Table pF3_43WTree = true :=
  by rfl

def nwF3_43Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  (.node (false,[((0,0),2)])
  (.node (false,[((0,0),4)])
  (.node (false,[((1,0),3)]) .empty .empty)
  (.node (false,[((1,1),1),((1,0),1)]) .empty .empty))
  (.node (false,[((1,0),1)])
  (.node (true,[]) .empty .empty)
  .empty))
  (.node (false,[((0,0),3)])
  (.node (false,[])
  (.node (false,[((2,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,0),2)])
  (.node (false,[((1,1),1),((2,0),1)]) .empty .empty)
  .empty)))
def nwF3_43WTree : BinTree (List ℕ) :=
  (.node [0]
  (.node [272629761,268697601]
  (.node [675283458,402915329,738459650,604242433]
  (.node [612368386,541327361,608436737] .empty .empty)
  (.node [276824065,272891905] .empty .empty))
  (.node [0]
  (.node [] .empty .empty)
  .empty))
  (.node [541065218,335806465,604242433]
  (.node []
  (.node [0] .empty .empty)
  .empty)
  (.node [276824065,272891905]
  (.node [276824065,272891905] .empty .empty)
  .empty)))
set_option maxHeartbeats 16000000 in
theorem nwF3_43_valid : checkNonWTreeFin3 4 3 nwF3_43Table nwF3_43Table nwF3_43WTree = true :=
  by rfl

private theorem cap1_4_3_00 : cap1 4 3 0 0 = 19 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(4, 3)`, `n = 1..20` (`DDDDPNNNNNNNNNNNNNNN`). -/
theorem fin3_misere_4_3_le_20 :
    Misere3Draw 4 3 ([] : List (Fin 1)) ∧
    Misere3Draw 4 3 ([] : List (Fin 2)) ∧
    Misere3Draw 4 3 ([] : List (Fin 3)) ∧
    Misere3Draw 4 3 ([] : List (Fin 4)) ∧
    Misere3Loss 4 3 ([] : List (Fin 5)) ∧
    Misere3Win 4 3 ([] : List (Fin 6)) ∧
    Misere3Win 4 3 ([] : List (Fin 7)) ∧
    Misere3Win 4 3 ([] : List (Fin 8)) ∧
    Misere3Win 4 3 ([] : List (Fin 9)) ∧
    Misere3Win 4 3 ([] : List (Fin 10)) ∧
    Misere3Win 4 3 ([] : List (Fin 11)) ∧
    Misere3Win 4 3 ([] : List (Fin 12)) ∧
    Misere3Win 4 3 ([] : List (Fin 13)) ∧
    Misere3Win 4 3 ([] : List (Fin 14)) ∧
    Misere3Win 4 3 ([] : List (Fin 15)) ∧
    Misere3Win 4 3 ([] : List (Fin 16)) ∧
    Misere3Win 4 3 ([] : List (Fin 17)) ∧
    Misere3Win 4 3 ([] : List (Fin 18)) ∧
    Misere3Win 4 3 ([] : List (Fin 19)) ∧
    Misere3Win 4 3 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_43_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 1) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 268435457) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_43_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 2) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 335544322) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_43_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 3) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 402653187) (by rfl),
   nonWFin3_draw (α := Fin 4) (by omega) (by omega) nwF3_43_valid List.nodup_nil (idx := 3) rfl (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 4) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 469762052) (by rfl),
   pOnlyFin3_loss (α := Fin 5) (by omega) (by omega) pF3_43_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 5) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h),
   pOnlyFin3_win (α := Fin 6) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 6) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 67109891) (by rfl),
   pOnlyFin3_win (α := Fin 7) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 7) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h) (w := 134218756) (by rfl),
   pOnlyFin3_win (α := Fin 8) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 8) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h) (w := 201327621) (by rfl),
   pOnlyFin3_win (α := Fin 9) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 9) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h) (w := 268436486) (by rfl),
   pOnlyFin3_win (α := Fin 10) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 10) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 335545351) (by rfl),
   pOnlyFin3_win (α := Fin 11) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 11) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h) (w := 402654216) (by rfl),
   pOnlyFin3_win (α := Fin 12) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 12) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 12)) (false, [((0, 0), 12)]) at h; exact h) (w := 469765635) (by rfl),
   pOnlyFin3_win (α := Fin 13) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 13) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 13)) (false, [((0, 0), 13)]) at h; exact h) (w := 469765635) (by rfl),
   pOnlyFin3_win (α := Fin 14) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 14) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 14)) (false, [((0, 0), 14)]) at h; exact h) (w := 469765635) (by rfl),
   pOnlyFin3_win (α := Fin 15) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 15) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 15)) (false, [((0, 0), 15)]) at h; exact h) (w := 469765635) (by rfl),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 16) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 16)) (false, [((0, 0), 16)]) at h; exact h) (w := 469765635) (by rfl),
   pOnlyFin3_win (α := Fin 17) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 17) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 17)) (false, [((0, 0), 17)]) at h; exact h) (w := 469765635) (by rfl),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 18) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 18)) (false, [((0, 0), 18)]) at h; exact h) (w := 469765635) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 19) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 19)) (false, [((0, 0), 19)]) at h; exact h) (w := 469765635) (by rfl),
   pOnlyFin3_win (α := Fin 20) (by omega) (by omega) pF3_43_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 3) (n := 20) (by omega) (by omega) (by omega); rw [cap1_4_3_00] at h; change Matches3 4 3 ([] : List (Fin 20)) (false, [((0, 0), 19)]) at h; exact h) (w := 469765635) (by rfl)⟩

end RunGameZ
