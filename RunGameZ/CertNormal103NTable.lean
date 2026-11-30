/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertNormal103NTableL
public import RunGameZ.CertNormal103NTableR

@[expose] public section

namespace RunGameZ

open BS

def pN103Table : BinTree BlockPos :=
    .node [((0,0),H)]
    (.node [((0,1),F 1),((1,1),F 1),((6,1),F 2)] pN103LL pN103LR)
    (.node [((0,1),F 1),((1,1),F 1),((4,1),F 1),((5,1),F 1),((6,1),F 1),((7,1),F 1)] pN103RL pN103RR)

end RunGameZ
