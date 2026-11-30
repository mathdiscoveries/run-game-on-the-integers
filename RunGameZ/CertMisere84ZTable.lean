/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertMisere84ZTable0
public import RunGameZ.CertMisere84ZTable1
public import RunGameZ.CertMisere84ZTable2
public import RunGameZ.CertMisere84ZTable3

@[expose] public section

namespace RunGameZ

open BS

def pM84ZTable : BinTree BlockPos :=
  .node [((0,1),L),((1,0),H)]
    (.node [((0,2),L),((2,0),H)]
      (.node [((0,2),L),((2,1),F 2),((2,0),H)] (.node [((0,2),L),((1,2),F 6),((2,0),H)] pM84ZS0 pM84ZS1) (.node [((1,2),F 3),((2,1),F 1),((3,0),H)] pM84ZS2 pM84ZS3))
      (.node [((0,2),L),((1,2),F 4),((2,0),H)] (.node [((1,2),F 1),((2,1),F 2),((3,0),H)] pM84ZS4 pM84ZS5) (.node [((1,2),F 5),((2,1),F 1),((3,0),H)] pM84ZS6 pM84ZS7)))
    (.node [((0,2),L),((2,1),F 1),((2,0),H)]
      (.node [((0,2),L),((2,1),F 3),((2,0),H)] (.node [((3,0),H)] pM84ZS8 pM84ZS9) (.node [((1,2),F 4),((2,1),F 1),((3,0),H)] pM84ZS10 pM84ZS11))
      (.node [((0,2),L),((1,2),F 5),((2,0),H)] (.node [((1,2),F 2),((2,1),F 3),((3,0),H)] pM84ZS12 pM84ZS13) (.node [((1,2),F 6),((2,1),F 1),((3,0),H)] pM84ZS14 pM84ZS15)))

end RunGameZ
