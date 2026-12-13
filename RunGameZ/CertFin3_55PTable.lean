/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_55PTable0
public import RunGameZ.CertFin3_55PTable1
public import RunGameZ.CertFin3_55PTable2
public import RunGameZ.CertFin3_55PTable3

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_55Table : BinTree Fin3State :=
  (.node (false,[((0,0),13)])
  (.node (false,[((0,0),15)])
  (.node (false,[((0,1),5),((1,0),8)])
  (.node (false,[((0,1),5),((1,0),13)])
  pF3_55S0
  pF3_55S1)
  (.node (false,[((1,1),2),((1,0),9)])
  pF3_55S2
  pF3_55S3))
  (.node (false,[((0,1),5),((1,0),11)])
  (.node (false,[((1,1),6),((2,0),5)])
  pF3_55S4
  pF3_55S5)
  (.node (false,[((1,1),4),((1,0),7)])
  pF3_55S6
  pF3_55S7)))
  (.node (false,[((1,0),11)])
  (.node (false,[((0,1),5),((1,0),10)])
  (.node (false,[((0,1),5),((1,0),14)])
  pF3_55S8
  pF3_55S9)
  (.node (false,[((1,1),3),((1,0),8)])
  pF3_55S10
  pF3_55S11))
  (.node (false,[((0,1),5),((1,0),12)])
  (.node (false,[((1,1),1),((1,0),10)])
  pF3_55S12
  pF3_55S13)
  (.node (false,[((1,1),5),((1,0),6)])
  pF3_55S14
  pF3_55S15))))

end RunGameZ
