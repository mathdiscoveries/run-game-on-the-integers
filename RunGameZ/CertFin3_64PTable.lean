/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_64PTable0
public import RunGameZ.CertFin3_64PTable1

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_64Table : BinTree Fin3State :=
  (.node (false,[((0,0),11)])
  (.node (false,[((0,0),13)])
  (.node (false,[((0,1),8),((1,0),1)])
  pF3_64S0
  pF3_64S1)
  (.node (false,[((0,1),2),((1,0),12)])
  pF3_64S2
  pF3_64S3))
  (.node (false,[((0,0),14)])
  (.node (false,[((1,0),11)])
  pF3_64S4
  pF3_64S5)
  (.node (false,[((0,1),3),((1,0),12)])
  pF3_64S6
  pF3_64S7)))

end RunGameZ
