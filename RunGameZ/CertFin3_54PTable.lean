/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_54PTable0

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_54Table : BinTree Fin3State :=
  (.node (false,[((0,0),11)])
  (.node (false,[((1,0),7)])
  pF3_54S0
  pF3_54S1)
  (.node (false,[((0,1),8)])
  pF3_54S2
  pF3_54S3))

end RunGameZ
