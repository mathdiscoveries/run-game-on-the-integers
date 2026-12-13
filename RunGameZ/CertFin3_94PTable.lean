/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_94PTable0
public import RunGameZ.CertFin3_94PTable1

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_94Table : BinTree Fin3State :=
  (.node (false,[((0,0),15)])
  (.node (false,[((0,0),17)])
  (.node (false,[((0,1),2),((1,0),13)])
  pF3_94S0
  pF3_94S1)
  (.node (false,[((0,1),2),((1,0),16)])
  pF3_94S2
  pF3_94S3))
  (.node (false,[((0,1),1),((1,0),12)])
  (.node (false,[((0,1),7),((1,0),10)])
  pF3_94S4
  pF3_94S5)
  (.node (false,[((1,1),1),((2,0),12)])
  pF3_94S6
  pF3_94S7)))

end RunGameZ
