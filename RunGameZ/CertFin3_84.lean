/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.FiniteTable3Val
public import RunGameZ.CertFin3_84PTable
public import RunGameZ.CertFin3_84PShard0
public import RunGameZ.CertFin3_84PShard1
public import RunGameZ.CertFin3_84PShard2
public import RunGameZ.CertFin3_84PShard3
public import RunGameZ.CertFin3_84PShard4
public import RunGameZ.CertFin3_84PShard5
public import RunGameZ.CertFin3_84PShard6
public import RunGameZ.CertFin3_84PShard7
public import RunGameZ.CertFin3_84PShard8
public import RunGameZ.CertFin3_84PShard9
public import RunGameZ.CertFin3_84PShard10
public import RunGameZ.CertFin3_84PShard11
public import RunGameZ.CertFin3_84PShard12
public import RunGameZ.CertFin3_84PShard13
public import RunGameZ.CertFin3_84PShard14
public import RunGameZ.CertFin3_84PShard15
public import RunGameZ.CertFin3_84NWTable
public import RunGameZ.CertFin3_84NWShard0
public import RunGameZ.CertFin3_84NWShard1
public import RunGameZ.CertFin3_84NWShard2
public import RunGameZ.CertFin3_84NWShard3

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_84WTree : BinTree (List ℕ) :=
  (.node [541066256,608175119,671351296,738460161,805569026,872677891,943718412,1006895621,1074004486,1145045001,1208222216,1275331081,1342439946,1409548811,1480589827,1547698179,1614807042,1677984271,1745092625,1812203023]
  (.node [1887440897,1954549760,2021658112,2088766464,2155874816,2222983168,2290091520,2357199872,2424308224,2491416576,2554593800]
  (.node [3426746379,3422814208,3498049545,3557031936,3624140800,3691249664,3758358528,3825467392,3892576256,3959685120,4026793984,4093902848,4165206026]
  (.node [6312435201,6383731725,6450846209,6517954050,6585058314,6652171776,6719280128,6786388480,6853496832,6920605184,6983778312,7050887177,7117996042,7189038592,7256145922,7323255296,6308495360,7386433547]
  pF3_84WS0
  pF3_84WS1)
  (.node [6312434689,8598324237,9537853953,9604961794,9672066058,9739179520,9806287872,9873396224,9940504576,10007612928,6983778312,7050887177,7117996042,10074719744,10141827074,10208936448,6308757504,7386433547]
  pF3_84WS2
  pF3_84WS3))
  (.node [5037621259,5104467970,5171577856,5238686720,4429709824,4496818689,4563927554,4631036416,4698145281,4765254144,4832363009,4899471872,4966580737,5100536331,5301862412,5167645706]
  (.node [8531216905,8598323725,8665438721,8736741377,8594391041,8799911937,8867020802,8934129667,8523087872,8992849920,9064153089,9131261953,9194176512,9269675526,9340715010,9403892745,8661500416,9471001100]
  pF3_84WS4
  pF3_84WS5)
  (.node [6312433665,8598323213,8665438209,10272375296,9672066058,9739179520,9806287872,9873396224,9940504576,10007612928,6983778312,7050887177,7117996042,10074719744,10141827074,10208936448,6308757504,7386433547]
  pF3_84WS6
  pF3_84WS7)))
  (.node [2621702665,2688811017,2751988224,2819097088,2886205953,2953314816,3020423681,3087532544,3154641409,3221750272,3288859137,3355968000]
  (.node [4232053249,4299161602,4366271488,4429709824,4496818689,4563927554,4631036416,4698145281,4765254144,4832363009,4899471872,4966580737,4295229962,4228120587,4362339337]
  (.node [7457474571,7524582413,7595890690,7662999553,7520649728,7730107393,7453540353,7789084673,7856193537,7923302401,7990411776,8057520640,8124629504,8195935747,8258846721,8330149900,8397261831,8464368652]
  pF3_84WS8
  pF3_84WS9)
  (.node [6312434177,8598323725,8665438721,9604961794,9672066058,9739179520,9806287872,9873396224,9940504576,10007612928,6983778312,7050887177,7117996042,10074719744,10141827074,10208936448,6308757504,7386433547]
  pF3_84WS10
  pF3_84WS11))
  (.node [5372908545,5440016898,5507126784,5574235648,5641344512,5704517121,5771626496,5846862339,5913970691,5981079043,6048187395,6115295747,6182404099,6245581318,5436080643,5368971268,5503190018]
  (.node [6312435201,8598324237,9537853953,9604961794,9672066058,9739179520,9806287872,9873396224,9940504576,10007612928,6983778312,7050887177,7117996042,10074719744,10141827074,10208936448,6308757504,7386433547]
  pF3_84WS12
  pF3_84WS13)
  (.node [10343159296,9739179520,10410268160,10477377024,10544480778,10611594241,10682897408,10536355841,10746069504,10813178880,10880287234,10947396099,11014504964,11081613829,11148722694,11207442948,10603465216,10335027205]
  pF3_84WS14
  pF3_84WS15))))
set_option maxHeartbeats 16000000 in
theorem pF3_84_valid : checkPTreeFin3 8 4 pF3_84Table pF3_84Table pF3_84WTree = true :=
  (checkPTreeFin3_node2 (by rfl) (checkPTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) pF3_84Shard0_valid pF3_84Shard1_valid pF3_84Shard2_valid pF3_84Shard3_valid pF3_84Shard4_valid pF3_84Shard5_valid pF3_84Shard6_valid pF3_84Shard7_valid) (checkPTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) pF3_84Shard8_valid pF3_84Shard9_valid pF3_84Shard10_valid pF3_84Shard11_valid pF3_84Shard12_valid pF3_84Shard13_valid pF3_84Shard14_valid pF3_84Shard15_valid))

def nwF3_84WTree : BinTree (List ℕ) :=
  (.node [0]
  (.node [809500673,805568513]
  nwF3_84WS0
  nwF3_84WS1)
  (.node [1614807042,872677377,1677983746]
  nwF3_84WS2
  nwF3_84WS3))
set_option maxHeartbeats 16000000 in
theorem nwF3_84_valid : checkNonWTreeFin3 8 4 nwF3_84Table nwF3_84Table nwF3_84WTree = true :=
  (checkNonWTreeFin3_node4 (by rfl) (by rfl) (by rfl) nwF3_84Shard0_valid nwF3_84Shard1_valid nwF3_84Shard2_valid nwF3_84Shard3_valid)

private theorem cap1_8_4_00 : cap1 8 4 0 0 = 239 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(8, 4)`, `n = 1..20` (`DDDDDDDDDDDNNNDNNNNP`). -/
theorem fin3_misere_8_4_le_20 :
    Misere3Draw 8 4 ([] : List (Fin 1)) ∧
    Misere3Draw 8 4 ([] : List (Fin 2)) ∧
    Misere3Draw 8 4 ([] : List (Fin 3)) ∧
    Misere3Draw 8 4 ([] : List (Fin 4)) ∧
    Misere3Draw 8 4 ([] : List (Fin 5)) ∧
    Misere3Draw 8 4 ([] : List (Fin 6)) ∧
    Misere3Draw 8 4 ([] : List (Fin 7)) ∧
    Misere3Draw 8 4 ([] : List (Fin 8)) ∧
    Misere3Draw 8 4 ([] : List (Fin 9)) ∧
    Misere3Draw 8 4 ([] : List (Fin 10)) ∧
    Misere3Draw 8 4 ([] : List (Fin 11)) ∧
    Misere3Win 8 4 ([] : List (Fin 12)) ∧
    Misere3Win 8 4 ([] : List (Fin 13)) ∧
    Misere3Win 8 4 ([] : List (Fin 14)) ∧
    Misere3Draw 8 4 ([] : List (Fin 15)) ∧
    Misere3Win 8 4 ([] : List (Fin 16)) ∧
    Misere3Win 8 4 ([] : List (Fin 17)) ∧
    Misere3Win 8 4 ([] : List (Fin 18)) ∧
    Misere3Win 8 4 ([] : List (Fin 19)) ∧
    Misere3Loss 8 4 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 1) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 805306369) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 2) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 872415234) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 3) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 939524099) (by rfl),
   nonWFin3_draw (α := Fin 4) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 3) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 4) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 1006632964) (by rfl),
   nonWFin3_draw (α := Fin 5) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 4) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 5) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h) (w := 1073741829) (by rfl),
   nonWFin3_draw (α := Fin 6) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 5) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 6) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 1140850694) (by rfl),
   nonWFin3_draw (α := Fin 7) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 6) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 7) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h) (w := 1207959559) (by rfl),
   nonWFin3_draw (α := Fin 8) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 7) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 8) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h) (w := 1275068424) (by rfl),
   nonWFin3_draw (α := Fin 9) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 8) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 9) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h) (w := 1342177289) (by rfl),
   nonWFin3_draw (α := Fin 10) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 9) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 10) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 1409286154) (by rfl),
   nonWFin3_draw (α := Fin 11) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 10) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 11) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h) (w := 1476395530) (by rfl),
   pOnlyFin3_win (α := Fin 12) (by omega) (by omega) pF3_84_valid List.nodup_nil (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 12) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 12)) (false, [((0, 0), 12)]) at h; exact h) (w := 67108875) (by rfl),
   pOnlyFin3_win (α := Fin 13) (by omega) (by omega) pF3_84_valid List.nodup_nil (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 13) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 13)) (false, [((0, 0), 13)]) at h; exact h) (w := 134223872) (by rfl),
   pOnlyFin3_win (α := Fin 14) (by omega) (by omega) pF3_84_valid List.nodup_nil (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 14) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 14)) (false, [((0, 0), 14)]) at h; exact h) (w := 201327116) (by rfl),
   nonWFin3_draw (α := Fin 15) (by omega) (by omega) nwF3_84_valid List.nodup_nil (idx := 11) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 15) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 15)) (false, [((0, 0), 15)]) at h; exact h) (w := 1543505931) (by rfl),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_84_valid List.nodup_nil (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 16) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 16)) (false, [((0, 0), 16)]) at h; exact h) (w := 268441603) (by rfl),
   pOnlyFin3_win (α := Fin 17) (by omega) (by omega) pF3_84_valid List.nodup_nil (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 17) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 17)) (false, [((0, 0), 17)]) at h; exact h) (w := 335550979) (by rfl),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_84_valid List.nodup_nil (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 18) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 18)) (false, [((0, 0), 18)]) at h; exact h) (w := 402655756) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_84_valid List.nodup_nil (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 19) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 19)) (false, [((0, 0), 19)]) at h; exact h) (w := 469762577) (by rfl),
   pOnlyFin3_loss (α := Fin 20) (by omega) (by omega) pF3_84_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 8) (d := 4) (n := 20) (by omega) (by omega) (by omega); rw [cap1_8_4_00] at h; change Matches3 8 4 ([] : List (Fin 20)) (false, [((0, 0), 20)]) at h; exact h)⟩

end RunGameZ
