/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.CertNormal65FinTable
public import RunGameZ.CertNormal65FinShard0
public import RunGameZ.CertNormal65FinShard1
public import RunGameZ.CertNormal65FinShard2
public import RunGameZ.CertNormal65FinShard3
public import RunGameZ.CertFiniteDecks

/-!
# Pure-Kernel Normal `(6, 5)` Certificate on All Large Finite Decks (`Fin n`, `n ≥ 90`)

Verifies the 1,106-P-node (`8,350` reply edges) `SharpFin` P-only strategy DAG across
four shards by pure kernel `rfl` (zero `native_decide`, zero external logs), proving:
- `normal_6_5_fin_ge_90 : ∀ n : ℕ, 90 ≤ n → NormalWin 6 5 ([] : List (Fin n))`
- `normal_6_5_fin_ge_251 : ∀ n : ℕ, 251 ≤ n → NormalWin 6 5 ([] : List (Fin n))`
- `prop_finite_decks_complete`: bundles `misere (5, 4)` (`n ≥ 34`), `misere (6, 4)`
  (`n ≥ 55`), and `normal (6, 5)` (`n ≥ 90` and `n ≥ 251`).
-/

@[expose] public section

namespace RunGameZ

def p65FinWTree : BinTree (List ℕ) :=
  .node [71303170,138679300,205784077,272630273,340000781,407109645,470288384,470288384,470288384,470288384,470288384,470288384,470288384,470288384,470288384,470288384,541066240,541066240,608175104,675283968,742392832,809501696,876610560,943719424,1010828288,1077937152,1145046016,1212154880,1279263744,1346372608,1413481472,1480590336,1547699200,1614808064,1681916417,1745356802,1812465664,1879574529,1946683392,2013792257,67371032,268699160,537140760]
    (.node [2088763393,2155872768,2223244806,2290353158,2357461510,2424569862,2491678726,2558787590,2625896454,2693005318,2760114182,2760114182,2760114182,2760114182,2760114182,2760114182,2760114182,2827223045,2894331908,2961440771,3024619008,3091727873,3158836736,3225945601,2084831245,2151940621] p65FinWLL p65FinWLR)
    (.node [3296985091,3363832832,3430941185,3498050049,3565158913,3632267777,3699376641,3766485505,3833594369,3900703233,3967811586,3288858624,4027056128,4098359302,4169662466,3964143104,3427271174,3360161798] p65FinWRL p65FinWRR)

set_option maxHeartbeats 1000000 in
theorem p65Fin_valid : checkPTreeSF 6 5 p65FinTable p65FinTable p65FinWTree = true :=
  checkPTreeSF_node4 (by rfl) (by rfl) (by rfl)
    p65FinShard0_valid p65FinShard1_valid p65FinShard2_valid p65FinShard3_valid

theorem openFin_normal_6_5_valid : checkSFReply 6 5 p65FinTable [((0, 0), 90)] 20483 = true := by rfl

/-- First Player wins normal `(6, 5)` on `Fin n` for every `n ≥ 90` (pure kernel, zero external logs). -/
theorem normal_6_5_fin_ge_90 (n : ℕ) (hn : 90 ≤ n) :
    NormalWin 6 5 ([] : List (Fin n)) := by
  have hc : capSF 6 5 0 0 = 90 := capSF_6_5_zero_zero
  have hm : MatchesSharpFin 6 5 ([] : List (Fin n)) [((0, 0), 90)] := by
    rw [← hc]; exact matchesSharpFin_nil_fin_ge (by omega) (by omega) (by omega)
  exact pOnlySF_win (α := Fin n) (by omega) (by omega)
    (by simp [Fintype.card_fin]; omega) p65Fin_valid
    List.nodup_nil hm openFin_normal_6_5_valid

/-- First Player wins normal `(6, 5)` on `Fin n` for every `n ≥ 251` (above the base-1 cap `cap1 6 5 0 0 = 251`). -/
theorem normal_6_5_fin_ge_251 (n : ℕ) (hn : 251 ≤ n) :
    NormalWin 6 5 ([] : List (Fin n)) :=
  normal_6_5_fin_ge_90 n (by omega)

/-- Complete large-finite-deck bundle in pure-kernel Lean 4:
`misere (5, 4)` for `n ≥ 34`, `misere (6, 4)` for `n ≥ 55`, and `normal (6, 5)` for `n ≥ 90` (hence `n ≥ 251`). -/
theorem prop_finite_decks_complete :
    (∀ n : ℕ, 34 ≤ n → MisereWin 5 4 ([] : List (Fin n))) ∧
    (∀ n : ℕ, 55 ≤ n → MisereWin 6 4 ([] : List (Fin n))) ∧
    (∀ n : ℕ, 90 ≤ n → NormalWin 6 5 ([] : List (Fin n))) ∧
    (∀ n : ℕ, 251 ≤ n → NormalWin 6 5 ([] : List (Fin n))) :=
  ⟨misere_5_4_fin_ge_34, misere_6_4_fin_ge_55, normal_6_5_fin_ge_90, normal_6_5_fin_ge_251⟩

end RunGameZ
