/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.FiniteTable3Val
public import RunGameZ.CertFin3_55PTable
public import RunGameZ.CertFin3_55PShard0
public import RunGameZ.CertFin3_55PShard1
public import RunGameZ.CertFin3_55PShard2
public import RunGameZ.CertFin3_55PShard3
public import RunGameZ.CertFin3_55PShard4
public import RunGameZ.CertFin3_55PShard5
public import RunGameZ.CertFin3_55PShard6
public import RunGameZ.CertFin3_55PShard7
public import RunGameZ.CertFin3_55PShard8
public import RunGameZ.CertFin3_55PShard9
public import RunGameZ.CertFin3_55PShard10
public import RunGameZ.CertFin3_55PShard11
public import RunGameZ.CertFin3_55PShard12
public import RunGameZ.CertFin3_55PShard13
public import RunGameZ.CertFin3_55PShard14
public import RunGameZ.CertFin3_55PShard15
public import RunGameZ.CertFin3_55NWTable
public import RunGameZ.CertFin3_55NWShard0
public import RunGameZ.CertFin3_55NWShard1

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_55WTree : BinTree (List ℕ) :=
  (.node [608177157,134479872,671350785,738459650,805568515,872677380,939786245,1006895110,1074003975,1141116928,1212153857,1279262720,1342441479]
  (.node [1413483527,1480590346,1547698698,1614807050,1681920512,1745093123,1812201988,1879310853,1946419718,2017461761,2080636937,2147750912,2214859777,2281967109,2349074441]
  (.node [608175109,805830656,3154640897,3225681920,1346375168,3288596995,3359899648,604241924,3422814212,3489923587,3557033984,3632267264,1342441472]
  (.node [6178210826,6245318668,6312690176,6379798528,6442976768,6241387011,6509822467,6174277636,6576930820,6644039684,6711148548,6778257412,6845366276,6912475140,6983782400,7050889221,7117996042,7180912640]
  pF3_55WS0
  pF3_55WS1)
  (.node [2424310275,2487746560,2554593281,2621702146,2688811011,2755919876,2823028741,2890137606,2957248004,3024359424,3091464712]
  pF3_55WS2
  pF3_55WS3))
  (.node [4366271496,4433379338,4500750848,4567859200,4634711040,4429447683,4697883139,4362338308,4764991492,4832100356,4899209220,4966318084,5037624320,5104731652,5171838984,4630775808]
  (.node [2424308227,2756182016,8393326593,8460435458,8531216384,8594653188,8669626881,2420375557,8728609795,8795718659,3091464708]
  pF3_55WS4
  pF3_55WS5)
  (.node [2424309251,2621964288,8732542978,8863088642,2688811011,2755919876,2823028741,2890137606,2957248004,3024359424,3091464712]
  pF3_55WS6
  pF3_55WS7)))
  (.node [2424310787,2487484416,2554593281,2621702146,2688811011,2755919876,2823028741,2890137606,2957248004,3024359424,3091464712]
  (.node [1413481479,3695181833,3762553344,3829661696,2353009152,3691250179,3892576771,1409548292,3959685124,4026793988,4093902852,4165208576,4232315908,4299423751,2349074432]
  (.node [7251952651,7319060493,7386432000,7453540352,7516718592,7315128835,7583564291,7248019460,7650672644,7717781508,7784890372,7851999236,7919108100,7986216964,8053325828,8124633600,8191739910,8258846731,8321763328]
  pF3_55WS8
  pF3_55WS9)
  (.node [2424309763,2554855424,8732543490,2621702146,2688811011,2755919876,2823028741,2890137606,2957248004,3024359424,3091464712]
  pF3_55WS10
  pF3_55WS11))
  (.node [5238686729,5305794571,5373166080,5440274432,5507126784,5301862915,5570298371,5234753540,5637406724,5704515588,5771624452,5838733316,5905842180,5977148928,6044256260,6111363081,5503191040]
  (.node [2424310787,2487484416,2554593281,2621702146,2688811011,2755919876,2823028741,2890137606,2957248004,3024359424,3091464712]
  pF3_55WS12
  pF3_55WS13)
  (.node [2424308739,2689073152,8732542466,8930197506,8531216896,2755919876,2823028741,2890137606,2957248004,3024359424,3091464712]
  pF3_55WS14
  pF3_55WS15))))
set_option maxHeartbeats 16000000 in
theorem pF3_55_valid : checkPTreeFin3 5 5 pF3_55Table pF3_55Table pF3_55WTree = true :=
  (checkPTreeFin3_node2 (by rfl) (checkPTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) pF3_55Shard0_valid pF3_55Shard1_valid pF3_55Shard2_valid pF3_55Shard3_valid pF3_55Shard4_valid pF3_55Shard5_valid pF3_55Shard6_valid pF3_55Shard7_valid) (checkPTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) pF3_55Shard8_valid pF3_55Shard9_valid pF3_55Shard10_valid pF3_55Shard11_valid pF3_55Shard12_valid pF3_55Shard13_valid pF3_55Shard14_valid pF3_55Shard15_valid))

def nwF3_55WTree : BinTree (List ℕ) :=
  (.node [0]
  nwF3_55WS0
  nwF3_55WS1)
set_option maxHeartbeats 16000000 in
theorem nwF3_55_valid : checkNonWTreeFin3 5 5 nwF3_55Table nwF3_55Table nwF3_55WTree = true :=
  (checkNonWTreeFin3_node2 (by rfl) nwF3_55Shard0_valid nwF3_55Shard1_valid)

private theorem cap1_5_5_00 : cap1 5 5 0 0 = 139 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(5, 5)`, `n = 1..20` (`DDDDDDDDDDDNPNPNNNNN`). -/
theorem fin3_misere_5_5_le_20 :
    Misere3Draw 5 5 ([] : List (Fin 1)) ∧
    Misere3Draw 5 5 ([] : List (Fin 2)) ∧
    Misere3Draw 5 5 ([] : List (Fin 3)) ∧
    Misere3Draw 5 5 ([] : List (Fin 4)) ∧
    Misere3Draw 5 5 ([] : List (Fin 5)) ∧
    Misere3Draw 5 5 ([] : List (Fin 6)) ∧
    Misere3Draw 5 5 ([] : List (Fin 7)) ∧
    Misere3Draw 5 5 ([] : List (Fin 8)) ∧
    Misere3Draw 5 5 ([] : List (Fin 9)) ∧
    Misere3Draw 5 5 ([] : List (Fin 10)) ∧
    Misere3Draw 5 5 ([] : List (Fin 11)) ∧
    Misere3Win 5 5 ([] : List (Fin 12)) ∧
    Misere3Loss 5 5 ([] : List (Fin 13)) ∧
    Misere3Win 5 5 ([] : List (Fin 14)) ∧
    Misere3Loss 5 5 ([] : List (Fin 15)) ∧
    Misere3Win 5 5 ([] : List (Fin 16)) ∧
    Misere3Win 5 5 ([] : List (Fin 17)) ∧
    Misere3Win 5 5 ([] : List (Fin 18)) ∧
    Misere3Win 5 5 ([] : List (Fin 19)) ∧
    Misere3Win 5 5 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_55_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 1) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 738197505) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_55_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 2) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 805306370) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_55_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 3) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 872415235) (by rfl),
   nonWFin3_draw (α := Fin 4) (by omega) (by omega) nwF3_55_valid List.nodup_nil (idx := 3) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 4) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 939524100) (by rfl),
   nonWFin3_draw (α := Fin 5) (by omega) (by omega) nwF3_55_valid List.nodup_nil (idx := 4) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 5) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h) (w := 1006632965) (by rfl),
   nonWFin3_draw (α := Fin 6) (by omega) (by omega) nwF3_55_valid List.nodup_nil (idx := 5) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 6) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 1073741830) (by rfl),
   nonWFin3_draw (α := Fin 7) (by omega) (by omega) nwF3_55_valid List.nodup_nil (idx := 6) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 7) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h) (w := 1140850695) (by rfl),
   nonWFin3_draw (α := Fin 8) (by omega) (by omega) nwF3_55_valid List.nodup_nil (idx := 7) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 8) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h) (w := 1207959560) (by rfl),
   nonWFin3_draw (α := Fin 9) (by omega) (by omega) nwF3_55_valid List.nodup_nil (idx := 8) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 9) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h) (w := 1275068936) (by rfl),
   nonWFin3_draw (α := Fin 10) (by omega) (by omega) nwF3_55_valid List.nodup_nil (idx := 9) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 10) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 1342177801) (by rfl),
   nonWFin3_draw (α := Fin 11) (by omega) (by omega) nwF3_55_valid List.nodup_nil (idx := 10) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 11) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h) (w := 1409288199) (by rfl),
   pOnlyFin3_win (α := Fin 12) (by omega) (by omega) pF3_55_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 12) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 12)) (false, [((0, 0), 12)]) at h; exact h) (w := 134217739) (by rfl),
   pOnlyFin3_loss (α := Fin 13) (by omega) (by omega) pF3_55_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 13) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 13)) (false, [((0, 0), 13)]) at h; exact h),
   pOnlyFin3_win (α := Fin 14) (by omega) (by omega) pF3_55_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 14) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 14)) (false, [((0, 0), 14)]) at h; exact h) (w := 201329160) (by rfl),
   pOnlyFin3_loss (α := Fin 15) (by omega) (by omega) pF3_55_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 15) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 15)) (false, [((0, 0), 15)]) at h; exact h),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_55_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 16) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 16)) (false, [((0, 0), 16)]) at h; exact h) (w := 268438026) (by rfl),
   pOnlyFin3_win (α := Fin 17) (by omega) (by omega) pF3_55_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 17) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 17)) (false, [((0, 0), 17)]) at h; exact h) (w := 335546891) (by rfl),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_55_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 18) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 18)) (false, [((0, 0), 18)]) at h; exact h) (w := 402655756) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_55_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 19) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 19)) (false, [((0, 0), 19)]) at h; exact h) (w := 469764621) (by rfl),
   pOnlyFin3_win (α := Fin 20) (by omega) (by omega) pF3_55_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 5) (n := 20) (by omega) (by omega) (by omega); rw [cap1_5_5_00] at h; change Matches3 5 5 ([] : List (Fin 20)) (false, [((0, 0), 20)]) at h; exact h) (w := 536873486) (by rfl)⟩

end RunGameZ
