/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_65PTable0
public import RunGameZ.CertFin3_65PTable1
public import RunGameZ.CertFin3_65PTable2
public import RunGameZ.CertFin3_65PTable3
public import RunGameZ.CertFin3_65PTable4
public import RunGameZ.CertFin3_65PTable5
public import RunGameZ.CertFin3_65PTable6
public import RunGameZ.CertFin3_65PTable7

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_65Table : BinTree Fin3State :=
  (.node (false,[((0,0),13)])
  (.node (false,[((0,0),17)])
  (.node (false,[((1,0),13)])
  (.node (false,[((0,1),2),((1,0),16)])
  (.node (false,[((0,1),6),((1,1),5)])
  pF3_65S0
  pF3_65S1)
  (.node (false,[((1,1),2),((1,0),13)])
  pF3_65S2
  pF3_65S3))
  (.node (false,[((0,1),2),((1,1),9)])
  (.node (false,[((0,2),9),((1,0),2)])
  pF3_65S4
  pF3_65S5)
  (.node (false,[((1,1),6),((1,0),9)])
  pF3_65S6
  pF3_65S7)))
  (.node (false,[((1,0),15)])
  (.node (false,[((2,0),11)])
  (.node (false,[((1,1),7),((1,0),4)])
  pF3_65S8
  pF3_65S9)
  (.node (false,[((1,1),4),((1,0),11)])
  pF3_65S10
  pF3_65S11))
  (.node (false,[((0,1),4),((1,1),7)])
  (.node (false,[((1,1),5),((2,0),10)])
  pF3_65S12
  pF3_65S13)
  (.node (false,[((0,2),5),((1,1),3),((1,0),7)])
  pF3_65S14
  pF3_65S15))))
  (.node (false,[((0,1),11)])
  (.node (false,[((0,1),14)])
  (.node (false,[((0,1),2),((1,0),17)])
  (.node (false,[((0,1),7),((1,1),4)])
  pF3_65S16
  pF3_65S17)
  (.node (false,[((1,1),3),((1,0),12)])
  pF3_65S18
  pF3_65S19))
  (.node (false,[((0,1),3),((1,1),8)])
  (.node (false,[((1,1),11)])
  pF3_65S20
  pF3_65S21)
  (.node (false,[((1,1),7),((1,0),8)])
  pF3_65S22
  pF3_65S23)))
  (.node (false,[((0,1),2),((1,0),15)])
  (.node (false,[((0,1),1),((2,0),10)])
  (.node (false,[((1,1),8),((1,0),3)])
  pF3_65S24
  pF3_65S25)
  (.node (false,[((1,1),5),((1,0),10)])
  pF3_65S26
  pF3_65S27))
  (.node (false,[((0,1),5),((1,1),6)])
  (.node (false,[((1,1),1),((1,0),14)])
  pF3_65S28
  pF3_65S29)
  (.node (false,[((0,2),5),((1,1),4),((1,0),6)])
  pF3_65S30
  pF3_65S31)))))

end RunGameZ
