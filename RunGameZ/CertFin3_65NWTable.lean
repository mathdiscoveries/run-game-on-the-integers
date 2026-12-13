/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_65NWTable0

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def nwF3_65Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  nwF3_65S0
  nwF3_65S1)

end RunGameZ
