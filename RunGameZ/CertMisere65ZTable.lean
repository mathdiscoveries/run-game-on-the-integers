/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertMisere65ZTable0
public import RunGameZ.CertMisere65ZTable1

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

open BS

def pM65ZTable : BinTree BlockPos :=
  (.node [((0,1),L),((1,0),H)]
  (.node [((0,2),L),((2,0),H)]
  (.node [((0,2),L),((2,1),F 2),((2,0),H)]
  (.node [((0,2),L),((1,2),F 2),((2,1),F 4),((2,0),H)]
  pM65ZS0
  pM65ZS1)
  (.node [((0,2),L),((2,1),F 10),((2,0),H)]
  pM65ZS2
  pM65ZS3))
  (.node [((0,2),L),((2,1),F 4),((2,0),H)]
  (.node [((0,2),L),((2,1),F 8),((2,0),H)]
  pM65ZS4
  pM65ZS5)
  (.node [((0,2),L),((2,1),F 12),((2,0),H)]
  pM65ZS6
  pM65ZS7)))
  (.node [((0,2),L),((2,1),F 1),((2,0),H)]
  (.node [((0,2),L),((1,2),F 1),((2,1),F 2),((2,0),H)]
  (.node [((0,2),L),((1,2),F 3),((2,1),F 4),((2,0),H)]
  pM65ZS8
  pM65ZS9)
  (.node [((0,2),L),((2,1),F 11),((2,0),H)]
  pM65ZS10
  pM65ZS11))
  (.node [((0,2),L),((1,2),F 1),((2,1),F 4),((2,0),H)]
  (.node [((0,2),L),((2,1),F 9),((2,0),H)]
  pM65ZS12
  pM65ZS13)
  (.node [((0,2),L),((2,1),F 13),((2,0),H)]
  pM65ZS14
  pM65ZS15))))

end RunGameZ
