/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_94NWTable0
public import RunGameZ.CertFin3_94NWTable1
public import RunGameZ.CertFin3_94NWTable2
public import RunGameZ.CertFin3_94NWTable3
public import RunGameZ.CertFin3_94NWTable4
public import RunGameZ.CertFin3_94NWTable5
public import RunGameZ.CertFin3_94NWTable6
public import RunGameZ.CertFin3_94NWTable7

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def nwF3_94Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  (.node (false,[((0,0),2)])
  (.node (false,[((0,0),4)])
  (.node (false,[((0,0),8)])
  (.node (false,[((1,0),1)])
  nwF3_94S0
  nwF3_94S1)
  (.node (false,[((1,0),9)])
  nwF3_94S2
  nwF3_94S3))
  (.node (false,[((0,0),12)])
  (.node (false,[((1,0),5)])
  nwF3_94S4
  nwF3_94S5)
  (.node (false,[((0,1),6),((1,0),13)])
  nwF3_94S6
  nwF3_94S7)))
  (.node (false,[((0,0),6)])
  (.node (false,[((0,0),10)])
  (.node (false,[((1,0),3)])
  nwF3_94S8
  nwF3_94S9)
  (.node (false,[((1,0),11)])
  nwF3_94S10
  nwF3_94S11))
  (.node (false,[((0,0),20)])
  (.node (false,[((1,0),7)])
  nwF3_94S12
  nwF3_94S13)
  (.node (false,[((2,0),2)])
  nwF3_94S14
  nwF3_94S15))))
  (.node (false,[((0,0),3)])
  (.node (false,[((0,0),5)])
  (.node (false,[((0,0),9)])
  (.node (false,[((0,1),2)])
  nwF3_94S16
  nwF3_94S17)
  (.node (false,[((1,0),10)])
  nwF3_94S18
  nwF3_94S19))
  (.node (false,[((0,0),13)])
  (.node (false,[((1,0),6)])
  nwF3_94S20
  nwF3_94S21)
  (.node (false,[((1,1),1)])
  nwF3_94S22
  nwF3_94S23)))
  (.node (false,[((0,0),7)])
  (.node (false,[((0,0),11)])
  (.node (false,[((1,0),4)])
  nwF3_94S24
  nwF3_94S25)
  (.node (false,[((0,1),2),((1,0),10)])
  nwF3_94S26
  nwF3_94S27))
  (.node (false,[])
  (.node (false,[((1,0),8)])
  nwF3_94S28
  nwF3_94S29)
  (.node (false,[((0,1),1),((2,0),1)])
  nwF3_94S30
  nwF3_94S31)))))

end RunGameZ
