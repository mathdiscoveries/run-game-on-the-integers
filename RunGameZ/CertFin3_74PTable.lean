/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_74PTable0
public import RunGameZ.CertFin3_74PTable1

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_74Table : BinTree Fin3State :=
  (.node (false,[((0,0),11)])
  (.node (false,[((0,1),9)])
  (.node (false,[((0,1),11),((1,0),1)])
  pF3_74S0
  pF3_74S1)
  (.node (false,[((1,0),14)])
  pF3_74S2
  pF3_74S3))
  (.node (false,[((1,0),11)])
  (.node (false,[((1,0),13)])
  pF3_74S4
  pF3_74S5)
  (.node (false,[((0,1),14),((1,0),1)])
  pF3_74S6
  pF3_74S7)))

end RunGameZ
