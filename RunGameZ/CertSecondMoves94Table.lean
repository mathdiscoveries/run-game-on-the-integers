/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertSecondMoves94Table0
public import RunGameZ.CertSecondMoves94Table1
public import RunGameZ.CertSecondMoves94Table2
public import RunGameZ.CertSecondMoves94Table3
public import RunGameZ.CertSecondMoves94Table4
public import RunGameZ.CertSecondMoves94Table5
public import RunGameZ.CertSecondMoves94Table6
public import RunGameZ.CertSecondMoves94Table7
public import RunGameZ.CertSecondMoves94Table8
public import RunGameZ.CertSecondMoves94Table9
public import RunGameZ.CertSecondMoves94Table10
public import RunGameZ.CertSecondMoves94Table11
public import RunGameZ.CertSecondMoves94Table12
public import RunGameZ.CertSecondMoves94Table13
public import RunGameZ.CertSecondMoves94Table14
public import RunGameZ.CertSecondMoves94Table15
public import RunGameZ.CertSecondMoves94Table16
public import RunGameZ.CertSecondMoves94Table17
public import RunGameZ.CertSecondMoves94Table18
public import RunGameZ.CertSecondMoves94Table19
public import RunGameZ.CertSecondMoves94Table20
public import RunGameZ.CertSecondMoves94Table21
public import RunGameZ.CertSecondMoves94Table22
public import RunGameZ.CertSecondMoves94Table23
public import RunGameZ.CertSecondMoves94Table24
public import RunGameZ.CertSecondMoves94Table25
public import RunGameZ.CertSecondMoves94Table26
public import RunGameZ.CertSecondMoves94Table27
public import RunGameZ.CertSecondMoves94Table28
public import RunGameZ.CertSecondMoves94Table29
public import RunGameZ.CertSecondMoves94Table30
public import RunGameZ.CertSecondMoves94Table31
public import RunGameZ.CertSecondMoves94Table32
public import RunGameZ.CertSecondMoves94Table33
public import RunGameZ.CertSecondMoves94Table34
public import RunGameZ.CertSecondMoves94Table35
public import RunGameZ.CertSecondMoves94Table36
public import RunGameZ.CertSecondMoves94Table37
public import RunGameZ.CertSecondMoves94Table38
public import RunGameZ.CertSecondMoves94Table39
public import RunGameZ.CertSecondMoves94Table40
public import RunGameZ.CertSecondMoves94Table41
public import RunGameZ.CertSecondMoves94Table42
public import RunGameZ.CertSecondMoves94Table43
public import RunGameZ.CertSecondMoves94Table44
public import RunGameZ.CertSecondMoves94Table45
public import RunGameZ.CertSecondMoves94Table46
public import RunGameZ.CertSecondMoves94Table47
public import RunGameZ.CertSecondMoves94Table48
public import RunGameZ.CertSecondMoves94Table49
public import RunGameZ.CertSecondMoves94Table50
public import RunGameZ.CertSecondMoves94Table51
public import RunGameZ.CertSecondMoves94Table52
public import RunGameZ.CertSecondMoves94Table53
public import RunGameZ.CertSecondMoves94Table54
public import RunGameZ.CertSecondMoves94Table55
public import RunGameZ.CertSecondMoves94Table56
public import RunGameZ.CertSecondMoves94Table57
public import RunGameZ.CertSecondMoves94Table58
public import RunGameZ.CertSecondMoves94Table59
public import RunGameZ.CertSecondMoves94Table60
public import RunGameZ.CertSecondMoves94Table61
public import RunGameZ.CertSecondMoves94Table62
public import RunGameZ.CertSecondMoves94Table63

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

open BS

def pSM94Table : BinTree BlockPos :=
  (.node [((0,0),B)]
  (.node [((0,2),L),((1,0),H)]
  (.node [((0,2),L),((1,1),F 2),((1,0),H)]
  (.node [((0,1),L),((2,0),H)]
  (.node [((0,1),L),((1,1),F 3),((2,1),F 8),((3,0),H)]
  (.node [((0,2),L),((2,1),F 5),((3,0),H)]
  pSM94S0
  pSM94S1)
  (.node [((0,2),L),((2,2),F 2),((3,1),F 11),((3,0),H)]
  pSM94S2
  pSM94S3))
  (.node [((1,2),F 5),((1,1),F 5),((2,0),H)]
  (.node [((0,2),L),((1,1),F 1),((2,1),F 4),((3,0),H)]
  pSM94S4
  pSM94S5)
  (.node [((0,2),L),((1,2),F 2),((2,2),F 1),((3,1),F 8),((3,0),H)]
  pSM94S6
  pSM94S7)))
  (.node [((0,2),L),((1,2),F 3),((2,1),F 3),((2,0),H)]
  (.node [((1,2),F 1),((1,1),F 5),((2,0),H)]
  (.node [((0,2),L),((1,2),F 4),((2,1),F 1),((3,0),H)]
  pSM94S8
  pSM94S9)
  (.node [((0,2),L),((1,2),F 1),((2,2),F 2),((3,1),F 10),((3,0),H)]
  pSM94S10
  pSM94S11))
  (.node [((0,2),L),((1,1),F 1),((3,0),H)]
  (.node [((0,2),L),((1,1),F 1),((2,1),F 10),((3,0),H)]
  pSM94S12
  pSM94S13)
  (.node [((0,2),L),((1,2),F 2),((2,2),F 1),((3,1),F 12),((3,0),H)]
  pSM94S14
  pSM94S15))))
  (.node [((0,2),L),((1,1),F 4),((1,0),H)]
  (.node [((0,1),L),((1,1),F 2),((2,0),H)]
  (.node [((0,1),L),((1,1),F 5),((2,1),F 6),((3,0),H)]
  (.node [((0,2),L),((1,2),F 1),((2,1),F 3),((3,0),H)]
  pSM94S16
  pSM94S17)
  (.node [((0,2),L),((1,2),F 1),((2,2),F 2),((3,1),F 8),((3,0),H)]
  pSM94S18
  pSM94S19))
  (.node [((1,2),F 7),((1,1),F 5),((2,0),H)]
  (.node [((0,2),L),((2,1),F 7),((3,0),H)]
  pSM94S20
  pSM94S21)
  (.node [((0,2),L),((1,2),F 2),((2,2),F 1),((3,1),F 10),((3,0),H)]
  pSM94S22
  pSM94S23)))
  (.node [((0,2),L),((1,2),F 3),((2,1),F 5),((2,0),H)]
  (.node [((1,2),F 3),((1,1),F 5),((2,0),H)]
  (.node [((0,2),L),((2,1),F 2),((3,0),H)]
  pSM94S24
  pSM94S25)
  (.node [((0,2),L),((1,2),F 1),((2,2),F 6),((3,1),F 8),((3,0),H)]
  pSM94S26
  pSM94S27))
  (.node [((1,2),F 3),((1,1),F 3),((2,0),H)]
  (.node [((0,2),L),((2,2),F 2),((3,1),F 9),((3,0),H)]
  pSM94S28
  pSM94S29)
  (.node [((1,2),F 3),((2,2),F 1),((3,0),H)]
  pSM94S30
  pSM94S31)))))
  (.node [((0,2),L),((1,1),F 1),((1,0),H)]
  (.node [((0,2),L),((1,1),F 3),((1,0),H)]
  (.node [((0,1),L),((1,1),F 1),((2,0),H)]
  (.node [((0,1),L),((1,1),F 4),((2,1),F 7),((3,0),H)]
  (.node [((1,2),F 3),((2,1),F 1),((2,0),H)]
  pSM94S32
  pSM94S33)
  (.node [((0,2),L),((2,2),F 6),((3,1),F 8),((3,0),H)]
  pSM94S34
  pSM94S35))
  (.node [((1,2),F 6),((1,1),F 5),((2,0),H)]
  (.node [((0,2),L),((2,1),F 6),((3,0),H)]
  pSM94S36
  pSM94S37)
  (.node [((0,2),L),((1,2),F 2),((2,2),F 1),((3,1),F 9),((3,0),H)]
  pSM94S38
  pSM94S39)))
  (.node [((0,2),L),((1,2),F 3),((2,1),F 4),((2,0),H)]
  (.node [((1,2),F 2),((1,1),F 5),((2,0),H)]
  (.node [((0,2),L),((2,1),F 1),((3,0),H)]
  pSM94S40
  pSM94S41)
  (.node [((0,2),L),((1,2),F 1),((2,2),F 2),((3,1),F 11),((3,0),H)]
  pSM94S42
  pSM94S43))
  (.node [((0,2),L),((1,1),F 2),((2,1),F 9),((3,0),H)]
  (.node [((0,2),L),((2,2),F 2),((3,1),F 8),((3,0),H)]
  pSM94S44
  pSM94S45)
  (.node [((0,2),L),((1,2),F 2),((2,2),F 6),((3,1),F 8),((3,0),H)]
  pSM94S46
  pSM94S47))))
  (.node [((0,2),L),((1,1),F 5),((1,0),H)]
  (.node [((0,2),L),((1,2),F 3),((2,1),F 2),((2,0),H)]
  (.node [((1,1),F 35),((2,0),H)]
  (.node [((0,2),L),((1,2),F 2),((2,1),F 2),((3,0),H)]
  pSM94S48
  pSM94S49)
  (.node [((0,2),L),((1,2),F 1),((2,2),F 2),((3,1),F 9),((3,0),H)]
  pSM94S50
  pSM94S51))
  (.node [((1,2),F 3),((2,0),H)]
  (.node [((0,2),L),((2,1),F 8),((3,0),H)]
  pSM94S52
  pSM94S53)
  (.node [((0,2),L),((1,2),F 2),((2,2),F 1),((3,1),F 11),((3,0),H)]
  pSM94S54
  pSM94S55)))
  (.node [((0,2),L),((1,2),F 7),((2,1),F 2),((2,0),H)]
  (.node [((1,2),F 4),((1,1),F 5),((2,0),H)]
  (.node [((0,2),L),((2,1),F 3),((3,0),H)]
  pSM94S56
  pSM94S57)
  (.node [((0,2),L),((1,2),F 1),((2,1),F 8),((3,0),H)]
  pSM94S58
  pSM94S59))
  (.node [((1,2),F 2),((1,1),F 4),((2,0),H)]
  (.node [((0,2),L),((2,2),F 2),((3,1),F 10),((3,0),H)]
  pSM94S60
  pSM94S61)
  (.node [((1,2),F 4),((3,1),F 1),((3,0),H)]
  pSM94S62
  pSM94S63))))))

end RunGameZ
