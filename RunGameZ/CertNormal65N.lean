/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertNormal65NTable
public import RunGameZ.CertNormal65NShard0
public import RunGameZ.CertNormal65NShard1
public import RunGameZ.CertNormal65NShard2
public import RunGameZ.CertNormal65NShard3
public import RunGameZ.CertZ
public import RunGameZ.CertMisere64Z

@[expose] public section

namespace RunGameZ

open BS

def p65NWTree : BinTree (List ℕ) :=
  .node [44094722558,57248055806,1077938686,2554333182,7520388606,16244540414,46510637566,23958129664,17717002758,55901949952,21676429824,38654972928,23488370176,27649120256,47043582464,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720,58519198720]
    (.node [54639460352,54627139584] p65NWLL p65NWLR)
    (.node [35781869568,15783428608,15167127552,34771304960] p65NWRL p65NWRR)

theorem p65N_valid : checkPTreeHalfN 6 5 p65NTable p65NTable p65NWTree = true :=
  checkPTreeHalfN_node4 (by rfl) (by rfl) (by rfl) p65NShard0_valid p65NShard1_valid p65NShard2_valid p65NShard3_valid

theorem normal_6_5_N_second_wins : NormalLoss 6 5 ([] : List ℕ) :=
  pOnlyHalfN_loss (α := ℕ) (by omega) (by omega) p65N_valid
    List.nodup_nil (idx := 0) rfl (matchesHalfN_nil_nat (by omega) (by omega))

theorem not_normal_6_5_N_first_wins : ¬ NormalWin 6 5 ([] : List ℕ) :=
  not_normalWin_of_normalLoss normal_6_5_N_second_wins

theorem thm_normal65_complete :
    NormalWin 6 5 ([] : List ℚ) ∧ NormalLoss 6 5 ([] : List ℤ) ∧
    NormalLoss 6 5 ([] : List ℕ) :=
  ⟨normal_6_5_Q_first_wins, normal_6_5_Z_second_wins, normal_6_5_N_second_wins⟩

theorem normal_7_5_N_first_wins : NormalWin 7 5 ([] : List ℕ) :=
  nat_normal_lift (by omega) (by omega) normal_6_5_N_second_wins

theorem prop_normal75_complete :
    NormalWin 7 5 ([] : List ℚ) ∧ NormalWin 7 5 ([] : List ℕ) ∧
    NormalLoss 7 5 ([] : List ℤ) :=
  ⟨normal_7_5_Q_first_wins, normal_7_5_N_first_wins, normal_7_5_Z_second_wins⟩

end RunGameZ
