/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertMisere94ZTable0
public import RunGameZ.CertMisere94ZTable1
public import RunGameZ.CertMisere94ZTable2
public import RunGameZ.CertMisere94ZTable3

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

open BS

def pM94ZTable : BinTree BlockPos :=
  (.node [((0,0),B)]
  (.node [((0,2),L),((1,1),F 2),((1,0),H)]
  (.node [((1,2),F 1),((2,1),F 1),((2,0),H)]
  (.node [((1,2),F 5),((1,1),F 2),((2,0),H)]
  (.node [((1,1),F 8),((2,0),H)]
  pM94ZS0
  pM94ZS1)
  (.node [((1,1),F 16),((2,0),H)]
  pM94ZS2
  pM94ZS3))
  (.node [((1,2),F 2),((1,1),F 4),((2,0),H)]
  (.node [((1,1),F 12),((2,0),H)]
  pM94ZS4
  pM94ZS5)
  (.node [((1,1),F 20),((2,0),H)]
  pM94ZS6
  pM94ZS7)))
  (.node [((1,2),F 3),((2,1),F 1),((2,0),H)]
  (.node [((1,2),F 7),((1,1),F 2),((2,0),H)]
  (.node [((1,1),F 10),((2,0),H)]
  pM94ZS8
  pM94ZS9)
  (.node [((1,1),F 18),((2,0),H)]
  pM94ZS10
  pM94ZS11))
  (.node [((1,1),F 6),((2,0),H)]
  (.node [((1,1),F 14),((2,0),H)]
  pM94ZS12
  pM94ZS13)
  (.node [((1,1),F 22),((2,0),H)]
  pM94ZS14
  pM94ZS15))))
  (.node [((1,1),F 35),((2,0),H)]
  (.node [((1,2),F 3),((2,0),H)]
  (.node [((1,2),F 6),((1,1),F 2),((2,0),H)]
  (.node [((1,1),F 9),((2,0),H)]
  pM94ZS16
  pM94ZS17)
  (.node [((1,1),F 17),((2,0),H)]
  pM94ZS18
  pM94ZS19))
  (.node [((1,2),F 1),((1,1),F 5),((2,0),H)]
  (.node [((1,1),F 13),((2,0),H)]
  pM94ZS20
  pM94ZS21)
  (.node [((1,1),F 21),((2,0),H)]
  pM94ZS22
  pM94ZS23)))
  (.node [((1,2),F 4),((1,1),F 2),((2,0),H)]
  (.node [((1,2),F 3),((1,1),F 3),((2,0),H)]
  (.node [((1,1),F 11),((2,0),H)]
  pM94ZS24
  pM94ZS25)
  (.node [((1,1),F 19),((2,0),H)]
  pM94ZS26
  pM94ZS27))
  (.node [((1,1),F 7),((2,0),H)]
  (.node [((1,1),F 15),((2,0),H)]
  pM94ZS28
  pM94ZS29)
  (.node [((1,1),F 23),((2,0),H)]
  pM94ZS30
  pM94ZS31)))))

end RunGameZ
