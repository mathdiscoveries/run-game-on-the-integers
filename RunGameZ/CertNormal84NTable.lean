/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertNormal84NTableL
public import RunGameZ.CertNormal84NTableR

@[expose] public section

namespace RunGameZ

open BS

def pN84Table : BinTree BlockPos :=
    .node [((0,1),F 1),((1,0),H)]
    (.node [((0,2),F 1),((2,2),F 1),((3,1),F 1),((5,1),F 1)] pN84LL pN84LR)
    (.node [((0,2),F 1),((2,2),F 1),((3,1),F 1),((4,1),F 2),((5,1),F 1)] pN84RL pN84RR)

end RunGameZ
