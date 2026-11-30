/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertMisere55NTable
public import RunGameZ.CertMisere55NShard0
public import RunGameZ.CertMisere55NShard1

@[expose] public section

namespace RunGameZ

open BS

def pM55NWTree : BinTree (List ℕ) :=
  .node [21412184577,26713784321,7923040766,23760732670,8262780926,2826962430,2961179646,28059894270,22750167554,8187544066,13891797506,24968954884,25572934661,9198371846,19331810311,19667354632,23492559881,23492559881,23492559881,23492559881,23492559881,23492559881,23492559881,23492559881] pM55NWL pM55NWR

theorem pM55N_valid : checkPTreeMisere 5 5 pM55NTable pM55NTable pM55NWTree = true :=
  checkPTreeMisere_node2 (by rfl) pM55NShard0_valid pM55NShard1_valid

theorem pM55N_open_valid : checkMisereReply 5 5 pM55NTable [((0,0),H)] 2558 = true := by rfl
theorem misere_5_5_N_first_wins : MisereWin 5 5 ([] : List ℕ) :=
  pOnlyMisere_win (α := ℕ) (by omega) (by omega) pM55N_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_nat (by omega) (by omega)) pM55N_open_valid

end RunGameZ
