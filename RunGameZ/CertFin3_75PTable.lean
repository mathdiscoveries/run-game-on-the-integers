/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_75PTable0
public import RunGameZ.CertFin3_75PTable1
public import RunGameZ.CertFin3_75PTable2
public import RunGameZ.CertFin3_75PTable3
public import RunGameZ.CertFin3_75PTable4
public import RunGameZ.CertFin3_75PTable5
public import RunGameZ.CertFin3_75PTable6
public import RunGameZ.CertFin3_75PTable7
public import RunGameZ.CertFin3_75PTable8
public import RunGameZ.CertFin3_75PTable9
public import RunGameZ.CertFin3_75PTable10
public import RunGameZ.CertFin3_75PTable11
public import RunGameZ.CertFin3_75PTable12
public import RunGameZ.CertFin3_75PTable13
public import RunGameZ.CertFin3_75PTable14
public import RunGameZ.CertFin3_75PTable15

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_75Table : BinTree Fin3State :=
  (.node (false,[((0,0),15)])
  (.node (false,[((0,0),17)])
  (.node (false,[((0,1),11)])
  (.node (false,[((0,1),14),((1,0),4)])
  (.node (false,[((1,1),7),((1,0),6)])
  (.node (false,[((0,2),8),((1,0),7)])
  pF3_75S0
  pF3_75S1)
  (.node (false,[((0,1),8),((1,1),6),((2,0),4)])
  pF3_75S2
  pF3_75S3))
  (.node (false,[((0,1),1),((2,0),14)])
  (.node (false,[((1,1),2),((2,0),16)])
  pF3_75S4
  pF3_75S5)
  (.node (false,[((1,1),15),((1,0),3)])
  pF3_75S6
  pF3_75S7)))
  (.node (false,[((1,1),3),((1,0),10)])
  (.node (false,[((1,1),11),((1,0),2)])
  (.node (false,[((0,1),13),((2,0),2)])
  pF3_75S8
  pF3_75S9)
  (.node (false,[((1,1),11),((1,0),7)])
  pF3_75S10
  pF3_75S11))
  (.node (false,[((0,2),4),((1,0),11)])
  (.node (false,[((0,1),4),((1,1),14)])
  pF3_75S12
  pF3_75S13)
  (.node (false,[((1,2),8),((2,1),1)])
  pF3_75S14
  pF3_75S15))))
  (.node (false,[((0,1),1),((1,0),14)])
  (.node (false,[((1,1),1),((1,0),12)])
  (.node (false,[((1,1),9),((1,0),4)])
  (.node (false,[((0,2),1),((1,1),9),((1,0),5)])
  pF3_75S16
  pF3_75S17)
  (.node (false,[((0,1),10),((1,1),4),((2,0),4)])
  pF3_75S18
  pF3_75S19))
  (.node (false,[((0,2),2),((1,0),13)])
  (.node (false,[((0,1),2),((2,0),16)])
  pF3_75S20
  pF3_75S21)
  (.node (false,[((0,2),17),((1,0),1)])
  pF3_75S22
  pF3_75S23)))
  (.node (false,[((1,1),5),((1,0),8)])
  (.node (false,[((1,1),13)])
  (.node (false,[((0,2),14),((1,0),1)])
  pF3_75S24
  pF3_75S25)
  (.node (false,[((0,1),14),((2,0),4)])
  pF3_75S26
  pF3_75S27))
  (.node (false,[((0,2),6),((1,0),9)])
  (.node (false,[((0,1),6),((1,1),8),((2,0),4)])
  pF3_75S28
  pF3_75S29)
  (.node (false,[((0,2),2),((1,2),7)])
  pF3_75S30
  pF3_75S31)))))
  (.node (false,[((0,0),20)])
  (.node (false,[((1,0),13)])
  (.node (false,[((2,0),13)])
  (.node (false,[((1,1),8),((1,0),5)])
  (.node (false,[((0,2),9),((1,0),6)])
  pF3_75S32
  pF3_75S33)
  (.node (false,[((0,1),9),((1,1),5),((2,0),4)])
  pF3_75S34
  pF3_75S35))
  (.node (false,[((0,2),1),((1,0),14)])
  (.node (false,[((0,1),1),((1,1),1),((2,0),16)])
  pF3_75S36
  pF3_75S37)
  (.node (false,[((0,2),3),((1,1),13),((1,0),2)])
  pF3_75S38
  pF3_75S39)))
  (.node (false,[((1,1),4),((1,0),9)])
  (.node (false,[((1,1),12),((1,0),1)])
  (.node (false,[((0,2),2),((1,1),11),((1,0),2)])
  pF3_75S40
  pF3_75S41)
  (.node (false,[((1,1),12),((1,0),6)])
  pF3_75S42
  pF3_75S43))
  (.node (false,[((0,2),5),((1,0),10)])
  (.node (false,[((0,1),5),((1,1),10),((2,0),3)])
  pF3_75S44
  pF3_75S45)
  (.node (false,[((0,2),1),((1,2),8)])
  pF3_75S46
  pF3_75S47))))
  (.node (false,[((1,0),17)])
  (.node (false,[((1,1),2),((1,0),11)])
  (.node (false,[((1,1),10),((1,0),3)])
  (.node (false,[((0,2),1),((1,1),10),((1,0),4)])
  pF3_75S48
  pF3_75S49)
  (.node (false,[((0,1),11),((1,1),3),((2,0),4)])
  pF3_75S50
  pF3_75S51))
  (.node (false,[((0,2),3),((1,0),12)])
  (.node (false,[((0,1),3),((1,1),15)])
  pF3_75S52
  pF3_75S53)
  (.node (false,[((0,2),2),((1,1),16)])
  pF3_75S54
  pF3_75S55)))
  (.node (false,[((1,1),6),((1,0),7)])
  (.node (false,[((2,0),15)])
  (.node (false,[((0,2),14),((1,1),1)])
  pF3_75S56
  pF3_75S57)
  (.node (false,[((1,1),14),((1,0),4)])
  pF3_75S58
  pF3_75S59))
  (.node (false,[((0,1),8),((2,0),7)])
  (.node (false,[((0,1),7),((1,1),7),((2,0),4)])
  pF3_75S60
  pF3_75S61)
  (.node (false,[((0,2),3),((1,2),6)])
  pF3_75S62
  pF3_75S63))))))

end RunGameZ
