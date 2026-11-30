/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertMisere74NTable0
public import RunGameZ.CertMisere74NTable1
public import RunGameZ.CertMisere74NTable2
public import RunGameZ.CertMisere74NTable3

@[expose] public section

namespace RunGameZ

open BS

def pM74NTable : BinTree BlockPos :=
  .node [((0,1),F 4),((1,0),H)]
    (.node [((2,1),F 2),((2,0),H)]
      (.node [((0,2),F 2),((1,1),F 3),((2,0),H)] (.node [((0,2),F 4),((2,1),F 4),((2,0),H)] pM74NS0 pM74NS1) (.node [((0,2),F 2),((1,1),F 10),((2,0),H)] pM74NS2 pM74NS3))
      (.node [((0,2),F 1),((1,1),F 5),((2,0),H)] (.node [((0,2),F 2),((1,1),F 8),((2,0),H)] pM74NS4 pM74NS5) (.node [((0,2),F 2),((1,1),F 12),((2,0),H)] pM74NS6 pM74NS7)))
    (.node [((0,2),F 1),((1,1),F 2),((2,0),H)]
      (.node [((0,2),F 3),((1,1),F 1),((2,0),H)] (.node [((0,1),F 4),((1,1),F 6),((3,0),H)] pM74NS8 pM74NS9) (.node [((0,2),F 2),((1,1),F 11),((2,0),H)] pM74NS10 pM74NS11))
      (.node [((0,2),F 1),((1,1),F 6),((2,0),H)] (.node [((0,2),F 2),((1,1),F 9),((2,0),H)] pM74NS12 pM74NS13) (.node [((0,2),F 3),((1,1),F 12),((2,0),H)] pM74NS14 pM74NS15)))

end RunGameZ
