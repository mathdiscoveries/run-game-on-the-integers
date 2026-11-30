/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertNormal84NTable
public import RunGameZ.CertNormal84NShard0
public import RunGameZ.CertNormal84NShard1
public import RunGameZ.CertNormal84NShard2
public import RunGameZ.CertNormal84NShard3

@[expose] public section

namespace RunGameZ

open BS

def pN84WTree : BinTree (List ℕ) :=
  .node [31612472318,20342376446,2692747262,34905001470,10343156734,49668950526,31608537088,30601904128,20468465664,32883605504,30874533896,33357561865,33693106186,34095759371,34229977100,34431303693,26378240014,26378240014,26378240014,26378240014,26378240014,26378240014]
    (.node [21630287872,222560256,21609578496] pN84WLL pN84WLR)
    (.node [356777984,5792595968,826540544,23844880384,336068608] pN84WRL pN84WRR)

theorem pN84_valid : checkPTreeHalfN 8 4 pN84Table pN84Table pN84WTree = true :=
  checkPTreeHalfN_node4 (by rfl) (by rfl) (by rfl) pN84Shard0_valid pN84Shard1_valid pN84Shard2_valid pN84Shard3_valid

theorem pN84_open_valid : checkHalfNReply 8 4 pN84Table [((0,0),H)] 1022 = true := by rfl
theorem normal_8_4_N_first_wins : NormalWin 8 4 ([] : List ℕ) :=
  pOnlyHalfN_win (α := ℕ) (by omega) (by omega) pN84_valid
    List.nodup_nil (matchesHalfN_nil_nat (by omega) (by omega)) pN84_open_valid

end RunGameZ
