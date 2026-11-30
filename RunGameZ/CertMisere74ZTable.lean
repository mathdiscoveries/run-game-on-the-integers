/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertMisere74ZTableL
public import RunGameZ.CertMisere74ZTableR

@[expose] public section

namespace RunGameZ

open BS

def pM74ZTable : BinTree BlockPos :=
    .node [((0,1),L),((1,0),H)]
    (.node [((1,2),F 1),((2,1),F 9),((3,1),F 1),((4,0),H)] (.node [((1,2),F 2),((2,1),F 6),((3,1),F 1),((4,0),H)] pM74ZS0 pM74ZS1) (.node [((1,2),F 2),((2,1),F 5),((2,0),H)] pM74ZS2 pM74ZS3))
    (.node [((1,1),F 6),((2,1),F 5),((3,0),H)] (.node [((1,2),F 2),((2,1),F 8),((4,0),H)] pM74ZS4 pM74ZS5) (.node [((1,2),F 3),((2,1),F 6),((3,1),F 1),((4,0),H)] pM74ZS6 pM74ZS7))

end RunGameZ
