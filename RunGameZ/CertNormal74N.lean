/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertNormal74NTable
public import RunGameZ.CertNormal74NShard0
public import RunGameZ.CertNormal74NShard1

@[expose] public section

namespace RunGameZ

open BS

def pN74WTree : BinTree (List ℕ) :=
  .node [11882468862,2218787326,21680357886,20069745150,7855932414,20065814017,7852001280,16710371328,10871900160,11475877892,12012748804,20132921348,12616728580,13019381764,18186764292,11878531076,11878531076,11878531076,11878531076,11878531076] pN74WL pN74WR

theorem pN74_valid : checkPTreeHalfN 7 4 pN74Table pN74Table pN74WTree = true :=
  checkPTreeHalfN_node2 (by rfl) pN74Shard0_valid pN74Shard1_valid

theorem pN74_open_valid : checkHalfNReply 7 4 pN74Table [((0,0),H)] 3070 = true := by rfl
theorem normal_7_4_N_first_wins : NormalWin 7 4 ([] : List ℕ) :=
  pOnlyHalfN_win (α := ℕ) (by omega) (by omega) pN74_valid
    List.nodup_nil (matchesHalfN_nil_nat (by omega) (by omega)) pN74_open_valid

end RunGameZ
