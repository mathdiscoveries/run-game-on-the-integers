/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertMisere84NTable0
public import RunGameZ.CertMisere84NTable1

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

open BS

def pM84NTable : BinTree BlockPos :=
  (.node [((0,1),F 16),((1,0),H)]
  (.node [((1,1),F 27),((2,0),H)]
  (.node [((0,2),F 2),((1,2),F 6),((2,0),H)]
  pM84NS0
  pM84NS1)
  (.node [((0,2),F 4),((1,2),F 6),((2,0),H)]
  pM84NS2
  pM84NS3))
  (.node [((0,2),F 1),((1,2),F 6),((2,0),H)]
  (.node [((0,2),F 3),((1,2),F 6),((2,0),H)]
  pM84NS4
  pM84NS5)
  (.node [((0,2),F 5),((1,2),F 6),((2,0),H)]
  pM84NS6
  pM84NS7)))

end RunGameZ
