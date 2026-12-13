/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertMisere65NTable0
public import RunGameZ.CertMisere65NTable1
public import RunGameZ.CertMisere65NTable2
public import RunGameZ.CertMisere65NTable3

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

open BS

def pM65NTable : BinTree BlockPos :=
  (.node [((0,1),F 15),((1,0),H)]
  (.node [((1,2),F 10),((2,1),F 3),((2,0),H)]
  (.node [((0,2),F 2),((1,1),F 34),((2,0),H)]
  (.node [((0,2),F 6),((1,2),F 2),((2,1),F 5),((2,0),H)]
  pM65NS0
  pM65NS1)
  (.node [((0,2),F 10),((1,2),F 2),((2,1),F 1),((2,0),H)]
  pM65NS2
  pM65NS3))
  (.node [((0,2),F 4),((1,2),F 1),((2,1),F 8),((2,0),H)]
  (.node [((0,2),F 8),((2,1),F 5),((2,0),H)]
  pM65NS4
  pM65NS5)
  (.node [((0,2),F 12),((2,1),F 1),((2,0),H)]
  pM65NS6
  pM65NS7)))
  (.node [((0,2),F 1),((1,2),F 4),((2,1),F 8),((2,0),H)]
  (.node [((0,2),F 3),((1,2),F 3),((2,1),F 7),((2,0),H)]
  (.node [((0,2),F 7),((1,2),F 1),((2,1),F 5),((2,0),H)]
  pM65NS8
  pM65NS9)
  (.node [((0,2),F 11),((1,2),F 1),((2,1),F 1),((2,0),H)]
  pM65NS10
  pM65NS11))
  (.node [((0,2),F 5),((2,1),F 8),((2,0),H)]
  (.node [((0,2),F 9),((2,1),F 4),((2,0),H)]
  pM65NS12
  pM65NS13)
  (.node [((0,2),F 13),((2,0),H)]
  pM65NS14
  pM65NS15))))

end RunGameZ
