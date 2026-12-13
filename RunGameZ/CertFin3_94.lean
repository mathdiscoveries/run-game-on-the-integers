/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.FiniteTable3Val
public import RunGameZ.CertFin3_94PTable
public import RunGameZ.CertFin3_94PShard0
public import RunGameZ.CertFin3_94PShard1
public import RunGameZ.CertFin3_94PShard2
public import RunGameZ.CertFin3_94PShard3
public import RunGameZ.CertFin3_94PShard4
public import RunGameZ.CertFin3_94PShard5
public import RunGameZ.CertFin3_94PShard6
public import RunGameZ.CertFin3_94PShard7
public import RunGameZ.CertFin3_94NWTable
public import RunGameZ.CertFin3_94NWShard0
public import RunGameZ.CertFin3_94NWShard1
public import RunGameZ.CertFin3_94NWShard2
public import RunGameZ.CertFin3_94NWShard3
public import RunGameZ.CertFin3_94NWShard4
public import RunGameZ.CertFin3_94NWShard5
public import RunGameZ.CertFin3_94NWShard6
public import RunGameZ.CertFin3_94NWShard7
public import RunGameZ.CertFin3_94NWShard8
public import RunGameZ.CertFin3_94NWShard9
public import RunGameZ.CertFin3_94NWShard10
public import RunGameZ.CertFin3_94NWShard11
public import RunGameZ.CertFin3_94NWShard12
public import RunGameZ.CertFin3_94NWShard13
public import RunGameZ.CertFin3_94NWShard14
public import RunGameZ.CertFin3_94NWShard15
public import RunGameZ.CertFin3_94NWShard16
public import RunGameZ.CertFin3_94NWShard17
public import RunGameZ.CertFin3_94NWShard18
public import RunGameZ.CertFin3_94NWShard19
public import RunGameZ.CertFin3_94NWShard20
public import RunGameZ.CertFin3_94NWShard21
public import RunGameZ.CertFin3_94NWShard22
public import RunGameZ.CertFin3_94NWShard23
public import RunGameZ.CertFin3_94NWShard24
public import RunGameZ.CertFin3_94NWShard25
public import RunGameZ.CertFin3_94NWShard26
public import RunGameZ.CertFin3_94NWShard27
public import RunGameZ.CertFin3_94NWShard28
public import RunGameZ.CertFin3_94NWShard29
public import RunGameZ.CertFin3_94NWShard30
public import RunGameZ.CertFin3_94NWShard31

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_94WTree : BinTree (List ℕ) :=
  (.node [406848012,473956364,541065738,608174090,675287041,742395393,809503745,876612097,943720449,1010828801,1077937153,1145045505,1212153857,1275331083,1342441481]
  (.node [1413486595,1480595969,1547699211,1614813184,1681921536,1749028866,1816137218,1883245570,1950353922,2017462274,2084570626,2151678978,2218787330,2281963532,2349074441,2416181773,2483293193]
  (.node [406847500,3359637516,402915329,3430941193,3498049545,3557032448,3624141312,3699378689,3766487041,3833595393,3900703745,3967812097,4030988808,4093903360,4165206027]
  pF3_94WS0
  pF3_94WS1)
  (.node [4970256387,5037366273,5108669440,5175777281,5242885122,5309993474,5377101826,5444210178,5511318530,5578426882,5645535234,5712643586,5779751938,5846860290,4966318081,5910037514,5033427456,5977145358]
  pF3_94WS2
  pF3_94WS3))
  (.node [2554336768,2617507840,2692743177,2759856128,2826964480,2894072832,2961181184,3028289536,3095397888,3162506240,3229614592,3292790793,2550398976]
  (.node [1413483523,4232056833,4299165697,4366532610,4433382914,4500750336,2487226880,4571794434,4638902786,4706011138,4773119490,4840227842,4907336194,1409548294,4429449218,4228121093,2483293184]
  pF3_94WS4
  pF3_94WS5)
  (.node [6048191489,6111363072,6186598409,6253707272,6320819201,6387927553,6446907392,6514016256,6581125120,6648233984,6715342848,6044254208,6786646026]
  pF3_94WS6
  pF3_94WS7)))
set_option maxHeartbeats 16000000 in
theorem pF3_94_valid : checkPTreeFin3 9 4 pF3_94Table pF3_94Table pF3_94WTree = true :=
  (checkPTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) pF3_94Shard0_valid pF3_94Shard1_valid pF3_94Shard2_valid pF3_94Shard3_valid pF3_94Shard4_valid pF3_94Shard5_valid pF3_94Shard6_valid pF3_94Shard7_valid)

def nwF3_94WTree : BinTree (List ℕ) :=
  (.node [0]
  (.node [943718401,939786241]
  (.node [1950351363,2017460226,1077936129,2080636931]
  (.node [3091205121,1342439425,3158310917,3225419780,3288596484,3355705349,3422814214,3087269895]
  (.node [0]
  nwF3_94WS0
  nwF3_94WS1)
  (.node [9135197697,9198370817,9269414401,9336522753,9399697412,9466806277,9533915142,3498049537,9131261960]
  nwF3_94WS2
  nwF3_94WS3))
  (.node [5104468490,1610874881,5171580929,5238685704,5305794567,5372903430,5436080134,5503188999,5570297864,5637406729,5704515594,5771624970]
  (.node [8061453825,2151940097,8124628994,2357198849,8057520132]
  nwF3_94WS4
  nwF3_94WS5)
  (.node [11211374605,11278489090,11345597954,11412707329,11479815682,11546924546,11207442438,11610095622,11681399297,11748508162,11815617027,11882725892,11949834757,12016943622,12084052487,12146966534,12218270217,11274551813,11408770563]
  nwF3_94WS6
  nwF3_94WS7)))
  (.node [2420113413,1208221697,2487222275,2550398979,2617507844,2684616709]
  (.node [3963621377,1476657153,4030726151,4097835014,4164943877,4228120581,4295229446,4362338311,4429447176,3959685129]
  (.node [7927235073,1887436801,7923302402]
  nwF3_94WS8
  nwF3_94WS9)
  (.node [10141831681,10205003777,10276044808,10343153671,10410262534,10473439237,10540548102,10607656967,10674765832,4504682497,10137894922]
  nwF3_94WS10
  nwF3_94WS11))
  (.node [6580863506,6647971858,6715080721,6782197249,6849299980,6916408332,6983516684,7050625036,7117737987,7184846339,7251954691,7319063043,7386171395,7453279747,7520388099,7587496451,7650672656,7717781521,7784890897,7851999762]
  (.node [8396999169,8460173313,8531215873,8594391043,8661499908,2759852033,8393064454]
  nwF3_94WS12
  nwF3_94WS13)
  (.node [952107009,948174849]
  nwF3_94WS14
  nwF3_94WS15))))
  (.node [1883243009,1006895105,1879310338]
  (.node [2151677956,1141112833,2214854658,2281963523,2349072388]
  (.node [3493858817,1409548289,3560964102,3628072965,3691249668,3758358533,3825467398,3892576263,3489923080]
  (.node [943980545,940048385]
  nwF3_94WS16
  nwF3_94WS17)
  (.node [9604960257,9672065032,9739173895,9806282758,9873391621,9936568325,10003677190,10070786055,3967811585,9601024009]
  nwF3_94WS18
  nwF3_94WS19))
  (.node [5842671105,1677983745,5909774346,5976883209,6043992072,6111100935,6174277638,6241386503,6308495368,6375604233,6442713098,6509821963,5838733324]
  (.node [8195672065,2420375553,8262779905,8325955587,2692743169,8191737861]
  nwF3_94WS20
  nwF3_94WS21)
  (.node [0]
  nwF3_94WS22
  nwF3_94WS23)))
  (.node [2755660289,1275330561,2822766596,2885943299,2953052164,3020161029,2751725574]
  (.node [4500492801,1543766017,4567597064,4634705927,4701814790,4764991493,4832100358,4899209223,4966318088,5033426953,4496556042]
  (.node [7994344449,1950613505,2088763393,7990411267]
  nwF3_94WS24
  nwF3_94WS25)
  (.node [5104467978,1611137025,5100535810,10737680386,10804789250,10871898114,10939006978,11006115842,11073224706,11140333570,5175771137,5771624961]
  nwF3_94WS26
  nwF3_94WS27))
  (.node []
  (.node [8732544001,8795717633,8866760705,8933869057,8997044228,9064153093,3095396353,8728608775]
  nwF3_94WS28
  nwF3_94WS29)
  (.node [947912705,939786241]
  nwF3_94WS30
  nwF3_94WS31)))))
set_option maxHeartbeats 16000000 in
theorem nwF3_94_valid : checkNonWTreeFin3 9 4 nwF3_94Table nwF3_94Table nwF3_94WTree = true :=
  (checkNonWTreeFin3_node2 (by rfl) (checkNonWTreeFin3_node2 (by rfl) (checkNonWTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) nwF3_94Shard0_valid nwF3_94Shard1_valid nwF3_94Shard2_valid nwF3_94Shard3_valid nwF3_94Shard4_valid nwF3_94Shard5_valid nwF3_94Shard6_valid nwF3_94Shard7_valid) (checkNonWTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) nwF3_94Shard8_valid nwF3_94Shard9_valid nwF3_94Shard10_valid nwF3_94Shard11_valid nwF3_94Shard12_valid nwF3_94Shard13_valid nwF3_94Shard14_valid nwF3_94Shard15_valid)) (checkNonWTreeFin3_node2 (by rfl) (checkNonWTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) nwF3_94Shard16_valid nwF3_94Shard17_valid nwF3_94Shard18_valid nwF3_94Shard19_valid nwF3_94Shard20_valid nwF3_94Shard21_valid nwF3_94Shard22_valid nwF3_94Shard23_valid) (checkNonWTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) nwF3_94Shard24_valid nwF3_94Shard25_valid nwF3_94Shard26_valid nwF3_94Shard27_valid nwF3_94Shard28_valid nwF3_94Shard29_valid nwF3_94Shard30_valid nwF3_94Shard31_valid)))

private theorem cap1_9_4_00 : cap1 9 4 0 0 = 329 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(9, 4)`, `n = 1..20` (`DDDDDDDDDDDDDNPNPNND`). -/
theorem fin3_misere_9_4_le_20 :
    Misere3Draw 9 4 ([] : List (Fin 1)) ∧
    Misere3Draw 9 4 ([] : List (Fin 2)) ∧
    Misere3Draw 9 4 ([] : List (Fin 3)) ∧
    Misere3Draw 9 4 ([] : List (Fin 4)) ∧
    Misere3Draw 9 4 ([] : List (Fin 5)) ∧
    Misere3Draw 9 4 ([] : List (Fin 6)) ∧
    Misere3Draw 9 4 ([] : List (Fin 7)) ∧
    Misere3Draw 9 4 ([] : List (Fin 8)) ∧
    Misere3Draw 9 4 ([] : List (Fin 9)) ∧
    Misere3Draw 9 4 ([] : List (Fin 10)) ∧
    Misere3Draw 9 4 ([] : List (Fin 11)) ∧
    Misere3Draw 9 4 ([] : List (Fin 12)) ∧
    Misere3Draw 9 4 ([] : List (Fin 13)) ∧
    Misere3Win 9 4 ([] : List (Fin 14)) ∧
    Misere3Loss 9 4 ([] : List (Fin 15)) ∧
    Misere3Win 9 4 ([] : List (Fin 16)) ∧
    Misere3Loss 9 4 ([] : List (Fin 17)) ∧
    Misere3Win 9 4 ([] : List (Fin 18)) ∧
    Misere3Win 9 4 ([] : List (Fin 19)) ∧
    Misere3Draw 9 4 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 1) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 939524097) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 2) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 1006632962) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 3) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 1073742849) (by rfl),
   nonWFin3_draw (α := Fin 4) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 3) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 4) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 1140850692) (by rfl),
   nonWFin3_draw (α := Fin 5) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 4) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 5) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h) (w := 1207959557) (by rfl),
   nonWFin3_draw (α := Fin 6) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 5) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 6) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 1275068422) (by rfl),
   nonWFin3_draw (α := Fin 7) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 6) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 7) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h) (w := 1342177287) (by rfl),
   nonWFin3_draw (α := Fin 8) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 7) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 8) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h) (w := 1409286152) (by rfl),
   nonWFin3_draw (α := Fin 9) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 8) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 9) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h) (w := 1476395017) (by rfl),
   nonWFin3_draw (α := Fin 10) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 9) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 10) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 1543503882) (by rfl),
   nonWFin3_draw (α := Fin 11) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 10) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 11) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h) (w := 1610612747) (by rfl),
   nonWFin3_draw (α := Fin 12) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 11) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 12) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 12)) (false, [((0, 0), 12)]) at h; exact h) (w := 1677721612) (by rfl),
   nonWFin3_draw (α := Fin 13) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 12) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 13) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 13)) (false, [((0, 0), 13)]) at h; exact h) (w := 1744831499) (by rfl),
   pOnlyFin3_win (α := Fin 14) (by omega) (by omega) pF3_94_valid List.nodup_nil (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 14) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 14)) (false, [((0, 0), 14)]) at h; exact h) (w := 134218252) (by rfl),
   pOnlyFin3_loss (α := Fin 15) (by omega) (by omega) pF3_94_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 15) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 15)) (false, [((0, 0), 15)]) at h; exact h),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_94_valid List.nodup_nil (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 16) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 16)) (false, [((0, 0), 16)]) at h; exact h) (w := 201327629) (by rfl),
   pOnlyFin3_loss (α := Fin 17) (by omega) (by omega) pF3_94_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 17) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 17)) (false, [((0, 0), 17)]) at h; exact h),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_94_valid List.nodup_nil (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 18) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 18)) (false, [((0, 0), 18)]) at h; exact h) (w := 268439050) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_94_valid List.nodup_nil (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 19) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 19)) (false, [((0, 0), 19)]) at h; exact h) (w := 335545360) (by rfl),
   nonWFin3_draw (α := Fin 20) (by omega) (by omega) nwF3_94_valid List.nodup_nil (idx := 13) rfl (by have h := matches3_nil_fin (a := 9) (d := 4) (n := 20) (by omega) (by omega) (by omega); rw [cap1_9_4_00] at h; change Matches3 9 4 ([] : List (Fin 20)) (false, [((0, 0), 20)]) at h; exact h) (w := 1811942414) (by rfl)⟩

end RunGameZ
