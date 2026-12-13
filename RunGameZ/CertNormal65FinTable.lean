/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertNormal65FinTableL
public import RunGameZ.CertNormal65FinTableR

@[expose] public section

namespace RunGameZ

def p65FinTable : BinTree SFPos :=
  .node [((0,1),40),((1,0),3)]
    (.node [((1,1),24),((2,0),2)] p65FinLL p65FinLR)
    (.node [((0,2),1),((1,2),10),((2,1),4),((2,0),3)] p65FinRL p65FinRR)

end RunGameZ
