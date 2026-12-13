/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_84PTable0
public import RunGameZ.CertFin3_84PTable1
public import RunGameZ.CertFin3_84PTable2
public import RunGameZ.CertFin3_84PTable3

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_84Table : BinTree Fin3State :=
  (.node (false,[((0,0),20)])
  (.node (false,[((1,0),11)])
  (.node (false,[((0,1),1),((1,0),12)])
  (.node (false,[((0,1),1),((1,0),17)])
  pF3_84S0
  pF3_84S1)
  (.node (false,[((0,2),1),((1,1),1),((1,0),16)])
  pF3_84S2
  pF3_84S3))
  (.node (false,[((0,1),13),((1,0),3)])
  (.node (false,[((0,1),1),((1,1),2),((2,0),15)])
  pF3_84S4
  pF3_84S5)
  (.node (false,[((0,2),1),((1,1),3),((1,0),14)])
  pF3_84S6
  pF3_84S7)))
  (.node (false,[((0,1),12)])
  (.node (false,[((0,1),12),((1,0),3)])
  (.node (false,[((1,1),2),((2,0),16)])
  pF3_84S8
  pF3_84S9)
  (.node (false,[((0,2),1),((1,1),2),((1,0),15)])
  pF3_84S10
  pF3_84S11))
  (.node (false,[((0,1),5),((1,0),12)])
  (.node (false,[((0,2),1),((1,0),17)])
  pF3_84S12
  pF3_84S13)
  (.node (false,[((0,1),6),((2,0),12)])
  pF3_84S14
  pF3_84S15))))

end RunGameZ
