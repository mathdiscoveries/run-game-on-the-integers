/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertMisere94NTable0
public import RunGameZ.CertMisere94NTable1
public import RunGameZ.CertMisere94NTable2
public import RunGameZ.CertMisere94NTable3
public import RunGameZ.CertMisere94NTable4
public import RunGameZ.CertMisere94NTable5
public import RunGameZ.CertMisere94NTable6
public import RunGameZ.CertMisere94NTable7
public import RunGameZ.CertMisere94NTable8
public import RunGameZ.CertMisere94NTable9
public import RunGameZ.CertMisere94NTable10
public import RunGameZ.CertMisere94NTable11
public import RunGameZ.CertMisere94NTable12
public import RunGameZ.CertMisere94NTable13
public import RunGameZ.CertMisere94NTable14
public import RunGameZ.CertMisere94NTable15
public import RunGameZ.CertMisere94NTable16
public import RunGameZ.CertMisere94NTable17
public import RunGameZ.CertMisere94NTable18
public import RunGameZ.CertMisere94NTable19
public import RunGameZ.CertMisere94NTable20
public import RunGameZ.CertMisere94NTable21
public import RunGameZ.CertMisere94NTable22
public import RunGameZ.CertMisere94NTable23
public import RunGameZ.CertMisere94NTable24
public import RunGameZ.CertMisere94NTable25
public import RunGameZ.CertMisere94NTable26
public import RunGameZ.CertMisere94NTable27
public import RunGameZ.CertMisere94NTable28
public import RunGameZ.CertMisere94NTable29
public import RunGameZ.CertMisere94NTable30
public import RunGameZ.CertMisere94NTable31

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

open BS

def pM94NTable : BinTree BlockPos :=
  (.node [((0,0),H)]
  (.node [((1,1),F 1),((2,0),H)]
  (.node [((0,1),F 2),((1,1),F 3),((2,0),H)]
  (.node [((0,2),F 5),((1,0),H)]
  (.node [((1,2),F 1),((2,2),F 1),((3,1),F 1),((3,0),H)]
  (.node [((0,2),F 2),((1,2),F 2),((2,1),F 1),((3,0),H)]
  pM94NS0
  pM94NS1)
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 16),((3,0),H)]
  pM94NS2
  pM94NS3))
  (.node [((0,2),F 1),((2,2),F 4),((3,0),H)]
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 8),((3,0),H)]
  pM94NS4
  pM94NS5)
  (.node [((0,2),F 3),((2,1),F 3),((3,0),H)]
  pM94NS6
  pM94NS7)))
  (.node [((2,1),F 4),((3,0),H)]
  (.node [((0,1),F 1),((3,1),F 2),((4,0),H)]
  (.node [((0,2),F 2),((1,2),F 2),((2,1),F 5),((3,0),H)]
  pM94NS8
  pM94NS9)
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 20),((3,0),H)]
  pM94NS10
  pM94NS11))
  (.node [((0,2),F 1),((1,2),F 2),((2,0),H)]
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 12),((3,0),H)]
  pM94NS12
  pM94NS13)
  (.node [((0,2),F 2),((1,1),F 2),((2,1),F 7),((3,0),H)]
  pM94NS14
  pM94NS15))))
  (.node [((0,1),F 4),((1,1),F 1),((2,0),H)]
  (.node [((0,2),F 7),((1,0),H)]
  (.node [((1,2),F 1),((2,2),F 5),((3,0),H)]
  (.node [((0,1),F 2),((1,1),F 3),((2,1),F 3),((4,0),H)]
  pM94NS16
  pM94NS17)
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 18),((3,0),H)]
  pM94NS18
  pM94NS19))
  (.node [((0,2),F 1),((2,2),F 6),((3,0),H)]
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 10),((3,0),H)]
  pM94NS20
  pM94NS21)
  (.node [((0,2),F 2),((1,1),F 2),((2,1),F 5),((3,0),H)]
  pM94NS22
  pM94NS23)))
  (.node [((1,1),F 1),((2,1),F 1),((3,1),F 1),((4,0),H)]
  (.node [((0,2),F 1),((2,2),F 1),((3,0),H)]
  (.node [((0,2),F 2),((1,2),F 2),((2,1),F 7),((3,0),H)]
  pM94NS24
  pM94NS25)
  (.node [((0,1),F 3),((1,1),F 2),((3,1),F 1),((4,0),H)]
  pM94NS26
  pM94NS27))
  (.node [((1,2),F 1),((2,1),F 1),((2,0),H)]
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 14),((3,0),H)]
  pM94NS28
  pM94NS29)
  (.node [((0,2),F 2),((1,1),F 2),((2,1),F 9),((3,0),H)]
  pM94NS30
  pM94NS31)))))
  (.node [((0,1),F 1),((2,0),H)]
  (.node [((0,1),F 3),((1,1),F 2),((2,0),H)]
  (.node [((0,2),F 6),((1,0),H)]
  (.node [((1,2),F 1),((2,2),F 4),((3,0),H)]
  (.node [((0,2),F 2),((1,2),F 1),((2,1),F 3),((3,0),H)]
  pM94NS32
  pM94NS33)
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 17),((3,0),H)]
  pM94NS34
  pM94NS35))
  (.node [((0,2),F 1),((2,2),F 5),((3,0),H)]
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 9),((3,0),H)]
  pM94NS36
  pM94NS37)
  (.node [((0,2),F 3),((1,2),F 1),((2,1),F 3),((3,0),H)]
  pM94NS38
  pM94NS39)))
  (.node [((1,1),F 1),((3,1),F 2),((4,0),H)]
  (.node [((0,1),F 1),((2,1),F 1),((3,1),F 1),((4,0),H)]
  (.node [((0,2),F 2),((1,2),F 2),((2,1),F 6),((3,0),H)]
  pM94NS40
  pM94NS41)
  (.node [((0,2),F 2),((1,1),F 2),((2,1),F 4),((3,0),H)]
  pM94NS42
  pM94NS43))
  (.node [((0,2),F 2),((3,1),F 1),((3,0),H)]
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 13),((3,0),H)]
  pM94NS44
  pM94NS45)
  (.node [((0,2),F 2),((1,1),F 2),((2,1),F 8),((3,0),H)]
  pM94NS46
  pM94NS47))))
  (.node [((0,2),F 4),((1,0),H)]
  (.node [((0,2),F 8),((1,0),H)]
  (.node [((1,2),F 1),((2,2),F 6),((3,0),H)]
  (.node [((0,1),F 2),((1,1),F 3),((2,1),F 4),((3,1),F 6),((4,0),H)]
  pM94NS48
  pM94NS49)
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 19),((3,0),H)]
  pM94NS50
  pM94NS51))
  (.node [((1,2),F 3),((2,0),H)]
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 11),((3,0),H)]
  pM94NS52
  pM94NS53)
  (.node [((0,2),F 2),((1,1),F 2),((2,1),F 6),((3,0),H)]
  pM94NS54
  pM94NS55)))
  (.node [((1,2),F 1),((2,2),F 1),((3,0),H)]
  (.node [((0,2),F 1),((2,2),F 1),((3,1),F 1),((3,0),H)]
  (.node [((0,1),F 2),((1,1),F 3),((2,1),F 8),((3,1),F 1),((4,0),H)]
  pM94NS56
  pM94NS57)
  (.node [((0,2),F 3),((1,2),F 1),((2,1),F 1),((3,0),H)]
  pM94NS58
  pM94NS59))
  (.node [((0,1),F 2),((1,1),F 3),((3,1),F 1),((4,0),H)]
  (.node [((0,2),F 2),((1,2),F 3),((3,1),F 15),((3,0),H)]
  pM94NS60
  pM94NS61)
  (.node [((0,2),F 3),((1,2),F 2),((2,2),F 1),((3,1),F 8),((3,0),H)]
  pM94NS62
  pM94NS63))))))

end RunGameZ
