/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertFin3_75NWTable0

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def nwF3_75Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  (.node (false,[((0,0),2)])
  nwF3_75S0
  nwF3_75S1)
  (.node (false,[((0,0),3)])
  nwF3_75S2
  nwF3_75S3))

end RunGameZ
