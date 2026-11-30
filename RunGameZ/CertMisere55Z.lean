/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertMisere55ZTable
public import RunGameZ.CertMisere55ZShard0
public import RunGameZ.CertMisere55ZShard1

@[expose] public section

namespace RunGameZ

open BS

def pM55ZWTree : BinTree (List ℕ) :=
  .node [2889875966,2890137600,9869459457,14634189313,2219050496,3829661700,9601024005,5574495232,20338442247,20137115656,17989636608,17989636608,17989636608,17989636608,17989636608,17989636608,17989636608,17989636608,17989636608,17989636608,2886203904,2890137600,9869459457,14634189313,2219050496,3829661700,9601024005,5574495232,20338442247,20137115656,17989636608,17989636608,17989636608,17989636608,17989636608,17989636608,17989636608,17989636608,17989636608,17989636608] pM55ZWL pM55ZWR

theorem pM55Z_valid : checkPTreeMisere 5 5 pM55ZTable pM55ZTable pM55ZWTree = true :=
  checkPTreeMisere_node2 (by rfl) pM55ZShard0_valid pM55ZShard1_valid

theorem pM55Z_open_valid : checkMisereReply 5 5 pM55ZTable [((0,0),B)] 261118 = true := by rfl
theorem misere_5_5_Z_first_wins : MisereWin 5 5 ([] : List ℤ) :=
  pOnlyMisere_win (α := ℤ) (by omega) (by omega) pM55Z_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_int (by omega) (by omega)) pM55Z_open_valid

end RunGameZ
