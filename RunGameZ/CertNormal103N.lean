/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertNormal103NTable
public import RunGameZ.CertNormal103NShard0
public import RunGameZ.CertNormal103NShard1
public import RunGameZ.CertNormal103NShard2
public import RunGameZ.CertNormal103NShard3

@[expose] public section

namespace RunGameZ

open BS

def pN103WTree : BinTree (List ℕ) :=
  .node [742392318,675283966,2755658238,5305795070,8795455998,8191476222,7855931902,15841886718,19465765374]
    (.node [16982999040] pN103WLL pN103WLR)
    (.node [13359120384] pN103WRL pN103WRR)

theorem pN103_valid : checkPTreeHalfN 10 3 pN103Table pN103Table pN103WTree = true :=
  checkPTreeHalfN_node4 (by rfl) (by rfl) (by rfl) pN103Shard0_valid pN103Shard1_valid pN103Shard2_valid pN103Shard3_valid

theorem normal_10_3_N_second_wins : NormalLoss 10 3 ([] : List ℕ) :=
  pOnlyHalfN_loss (α := ℕ) (by omega) (by omega) pN103_valid
    List.nodup_nil (idx := 0) rfl (matchesHalfN_nil_nat (by omega) (by omega))

end RunGameZ
