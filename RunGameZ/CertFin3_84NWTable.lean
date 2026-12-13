/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_84NWTable0

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def nwF3_84Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  (.node (false,[((0,0),2)])
  nwF3_84S0
  nwF3_84S1)
  (.node (false,[((0,0),3)])
  nwF3_84S2
  nwF3_84S3))

end RunGameZ
