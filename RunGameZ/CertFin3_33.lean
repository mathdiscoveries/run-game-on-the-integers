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

def pF3_33Table : BinTree Fin3State :=
  (.node (false,[((0,1),1),((1,0),2)])
  (.node (false,[((0,1),1),((1,0),3)])
  (.node (false,[((0,1),1),((1,0),5)]) .empty .empty)
  .empty)
  (.node (false,[((0,1),1),((1,0),4)])
  (.node (true,[]) .empty .empty)
  .empty))
def pF3_33WTree : BinTree (List ℕ) :=
  (.node [272629761,268697600,272891904]
  (.node [272629761,268697600,272891904,272891905]
  (.node [272629761,268697600,272891904,272891905,272891905,272891905] .empty .empty)
  .empty)
  (.node [272629761,268697600,272891904,272891905,272891905]
  (.node [] .empty .empty)
  .empty))
set_option maxHeartbeats 16000000 in
theorem pF3_33_valid : checkPTreeFin3 3 3 pF3_33Table pF3_33Table pF3_33WTree = true :=
  by rfl

def nwF3_33Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  (.node (false,[((0,0),2)])
  (.node (false,[]) .empty .empty)
  (.node (false,[((0,1),1),((1,0),1)]) .empty .empty))
  (.node (false,[((0,0),3)])
  (.node (false,[((1,0),1)]) .empty .empty)
  (.node (true,[]) .empty .empty)))
def nwF3_33WTree : BinTree (List ℕ) :=
  (.node [0]
  (.node [205520897,201588737]
  (.node [] .empty .empty)
  (.node [205520897,201588737] .empty .empty))
  (.node [406847490,268697601,402915841]
  (.node [0] .empty .empty)
  (.node [] .empty .empty)))
set_option maxHeartbeats 16000000 in
theorem nwF3_33_valid : checkNonWTreeFin3 3 3 nwF3_33Table nwF3_33Table nwF3_33WTree = true :=
  by rfl

private theorem cap1_3_3_00 : cap1 3 3 0 0 = 11 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(3, 3)`, `n = 1..20` (`DDDNNNNNNNNNNNNNNNNN`). -/
theorem fin3_misere_3_3_le_20 :
    Misere3Draw 3 3 ([] : List (Fin 1)) ∧
    Misere3Draw 3 3 ([] : List (Fin 2)) ∧
    Misere3Draw 3 3 ([] : List (Fin 3)) ∧
    Misere3Win 3 3 ([] : List (Fin 4)) ∧
    Misere3Win 3 3 ([] : List (Fin 5)) ∧
    Misere3Win 3 3 ([] : List (Fin 6)) ∧
    Misere3Win 3 3 ([] : List (Fin 7)) ∧
    Misere3Win 3 3 ([] : List (Fin 8)) ∧
    Misere3Win 3 3 ([] : List (Fin 9)) ∧
    Misere3Win 3 3 ([] : List (Fin 10)) ∧
    Misere3Win 3 3 ([] : List (Fin 11)) ∧
    Misere3Win 3 3 ([] : List (Fin 12)) ∧
    Misere3Win 3 3 ([] : List (Fin 13)) ∧
    Misere3Win 3 3 ([] : List (Fin 14)) ∧
    Misere3Win 3 3 ([] : List (Fin 15)) ∧
    Misere3Win 3 3 ([] : List (Fin 16)) ∧
    Misere3Win 3 3 ([] : List (Fin 17)) ∧
    Misere3Win 3 3 ([] : List (Fin 18)) ∧
    Misere3Win 3 3 ([] : List (Fin 19)) ∧
    Misere3Win 3 3 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_33_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 1) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 201326593) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_33_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 2) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 268435458) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_33_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 3) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 335544834) (by rfl),
   pOnlyFin3_win (α := Fin 4) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 4) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 514) (by rfl),
   pOnlyFin3_win (α := Fin 5) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 5) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h) (w := 67109379) (by rfl),
   pOnlyFin3_win (α := Fin 6) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 6) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 134218244) (by rfl),
   pOnlyFin3_win (α := Fin 7) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 7) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 8) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 8) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 9) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 9) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 10) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 10) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 11) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 11) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 12) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 12) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 12)) (false, [((0, 0), 11)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 13) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 13) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 13)) (false, [((0, 0), 11)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 14) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 14) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 14)) (false, [((0, 0), 11)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 15) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 15) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 15)) (false, [((0, 0), 11)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 16) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 16)) (false, [((0, 0), 11)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 17) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 17) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 17)) (false, [((0, 0), 11)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 18) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 18)) (false, [((0, 0), 11)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 19) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 19)) (false, [((0, 0), 11)]) at h; exact h) (w := 201327109) (by rfl),
   pOnlyFin3_win (α := Fin 20) (by omega) (by omega) pF3_33_valid List.nodup_nil (by have h := matches3_nil_fin (a := 3) (d := 3) (n := 20) (by omega) (by omega) (by omega); rw [cap1_3_3_00] at h; change Matches3 3 3 ([] : List (Fin 20)) (false, [((0, 0), 11)]) at h; exact h) (w := 201327109) (by rfl)⟩

end RunGameZ
