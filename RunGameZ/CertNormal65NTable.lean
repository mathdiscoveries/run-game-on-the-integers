/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertNormal65NTableL
public import RunGameZ.CertNormal65NTableR

@[expose] public section

namespace RunGameZ

open BS

def p65NTable : BinTree BlockPos :=
    .node [((0,0),H)]
    (.node [((0,1),F 1),((3,1),F 1)] p65NLL p65NLR)
    (.node [((0,1),F 1),((2,1),F 2),((3,1),F 1)] p65NRL p65NRR)

end RunGameZ
