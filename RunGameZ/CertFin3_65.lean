/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.FiniteTable3Val
public import RunGameZ.CertFin3_65PTable
public import RunGameZ.CertFin3_65PShard0
public import RunGameZ.CertFin3_65PShard1
public import RunGameZ.CertFin3_65PShard2
public import RunGameZ.CertFin3_65PShard3
public import RunGameZ.CertFin3_65PShard4
public import RunGameZ.CertFin3_65PShard5
public import RunGameZ.CertFin3_65PShard6
public import RunGameZ.CertFin3_65PShard7
public import RunGameZ.CertFin3_65PShard8
public import RunGameZ.CertFin3_65PShard9
public import RunGameZ.CertFin3_65PShard10
public import RunGameZ.CertFin3_65PShard11
public import RunGameZ.CertFin3_65PShard12
public import RunGameZ.CertFin3_65PShard13
public import RunGameZ.CertFin3_65PShard14
public import RunGameZ.CertFin3_65PShard15
public import RunGameZ.CertFin3_65PShard16
public import RunGameZ.CertFin3_65PShard17
public import RunGameZ.CertFin3_65PShard18
public import RunGameZ.CertFin3_65PShard19
public import RunGameZ.CertFin3_65PShard20
public import RunGameZ.CertFin3_65PShard21
public import RunGameZ.CertFin3_65PShard22
public import RunGameZ.CertFin3_65PShard23
public import RunGameZ.CertFin3_65PShard24
public import RunGameZ.CertFin3_65PShard25
public import RunGameZ.CertFin3_65PShard26
public import RunGameZ.CertFin3_65PShard27
public import RunGameZ.CertFin3_65PShard28
public import RunGameZ.CertFin3_65PShard29
public import RunGameZ.CertFin3_65PShard30
public import RunGameZ.CertFin3_65PShard31
public import RunGameZ.CertFin3_65NWTable
public import RunGameZ.CertFin3_65NWShard0
public import RunGameZ.CertFin3_65NWShard1

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_65WTree : BinTree (List ℕ) :=
  (.node [608174091,675282954,742396416,809504768,876613120,943721472,1010829824,1077938176,1141112839,1208221704,1275335168,138412032,1342439435]
  (.node [1413483018,335806464,1476657153,1543766018,1610874883,1677983748,1745092613,1812201478,1879310343,1946421763,2013530628,2080636938,2147748358,2214855179,2281967621,2349074953,2416182796]
  (.node [3162508293,608436224,3225681921,3292790786,3359899651,3427008516,3494117381,3561226246,3628335111,3695448064,3766484993,1350565888,3829663751]
  (.node [6782191627,6849300491,6920602125,6987710477,7054819851,7121928203,6778257409,7185106944,7252216320,7319325696,7390363654,7453541893,7516454913,7587759112,7654871554,7721981952,7789090817,7856199171]
  (.node [2487489024,2554596865,2621705217,2688813569,2755921921,2823030273,11954029569,12021137921,12088246273,10939269636,2483552261]
  pF3_65WS0
  pF3_65WS1)
  (.node [4840229383,14436795913,4974445066,5041553418,5108666880,5171839491,5238948356,5306057221,5373166086,5444208129,5507383305,5574497280,5641606145,5708713477,5775820809]
  pF3_65WS2
  pF3_65WS3))
  (.node [2487489024,2554596865,10477634565,10544745472,10607919616,10675028481,10742137346,10809246211,10880286721,10939269632,2483552257]
  (.node [13292274182,3091202560,13358858241,13426491396,13489668608,13556777473,13623886336,13690995201,13758104064,13355189254,3087532551]
  pF3_65WS4
  pF3_65WS5)
  (.node [4840227335,14638120968,15171322368,15242362881,5779755008,15305541632,5238948356,5306057221,5373166086,5444208129,5507383305,5574497280,5641606145,5708713477,5775820809]
  pF3_65WS6
  pF3_65WS7)))
  (.node [4840229895,4907336714,4974445066,5041553418,5108666880,5171839491,5238948356,5306057221,5373166086,5444208129,5507383305,5574497280,5641606145,5708713477,5775820809]
  (.node [9139391491,9202565120,9269673985,9336782850,9403891715,9471000580,9538109445,9605218310,9672328708,9739440128,9806545416]
  (.node [9538109445,12289574912,12356682242,12419859456,12486968321,12554077186,12624855043,12688034816,12755143681,12822252546,2487489024]
  pF3_65WS8
  pF3_65WS9)
  (.node [4840228359,14436794889,15107883018,14571012106,5108666880,5171839491,5238948356,5306057221,5373166086,5444208129,5507383305,5574497280,5641606145,5708713477,5775820809]
  pF3_65WS10
  pF3_65WS11))
  (.node [2487489024,2554596865,2621705217,2688813569,11073488384,11417159169,11484267521,11551375873,11618484225,10939269634,2483552259]
  (.node [4840227847,14436794377,14504165888,14571274240,5779755520,14432862723,14634189315,4836294660,14701297668,14768406532,14835515396,14906821120,14973928452,15041036295,5775820800]
  pF3_65WS12
  pF3_65WS13)
  (.node [15708193282,15771369472,15842149376,15909257218,15972696576,15905326593,16043737088,15838217218,16110584832,16181624836,16248733699,16315842562,16382951425,16446129668,16513241088]
  pF3_65WS14
  pF3_65WS15))))
  (.node [2487489024,2554596865,2621705217,2688813569,2755921921,2823030273,2890138625,2957246977,3024355329,3087532551,2483552265]
  (.node [3896772616,3963884545,4030992386,4098100738,4165210112,4232318464,4295494144,4362600454,4429710852,4496819717,4563928582,4631037447,4698145290,4765257221]
  (.node [7923042316,7990151180,8061452814,8128561166,8195670540,8262778892,7919108097,8329892864,8397001216,8464109568,8527285760,8594392581,8661501446,8724414465,8795718665,8862831618,8929942016,8997050881,9064159235]
  (.node [2487489024,2554596865,2621705217,2688813569,2755921921,2823030273,2890138625,12155355649,12222464001,10939269637,2483552262]
  pF3_65WS16
  pF3_65WS17)
  (.node [4840228871,14436795401,15107883530,5041553418,5108666880,5171839491,5238948356,5306057221,5373166086,5444208129,5507383305,5574497280,5641606145,5708713477,5775820809]
  pF3_65WS18
  pF3_65WS19))
  (.node [2487489024,2554596865,2621705217,11014507520,11077681152,11144790017,11211898882,11279007747,11346116612,10939269633,2483552258]
  (.node [9806545416,13833076744,13900186629,13967297536,14034405888,14097582080,14168622592,14235730944,14302839296,2491678720,14366017030]
  pF3_65WS20
  pF3_65WS21)
  (.node [4840226823,15376318471,15439757824,15510798338,5779754496,15577648640,15644753927,5306057221,5373166086,5444208129,5507383305,5574497280,5641606145,5708713477,5775820809]
  pF3_65WS22
  pF3_65WS23)))
  (.node [1413482506,336068608,5846860300,5913968652,5981078026,6048186378,1409548289,6115299328,6178474496,6245583361,6316622340,6375604225,6446908423,6509822464,6581130752,6648239617,6715347971]
  (.node [9202302985,9194176512,9877587460,9944696834,10007872512,10074981377,10142091264,10213130242,10276310016,10343416326,10410524680]
  (.node [9605218310,12893553667,12960662019,13023839232,13094880256,13161988608,12625117184,13225165828,12755143681,12822252546,2487489024]
  pF3_65WS24
  pF3_65WS25)
  (.node [4840227847,14436794377,14504165888,14571274240,5779755520,5171839491,5238948356,5306057221,5373166086,5444208129,5507383305,5574497280,5641606145,5708713477,5775820809]
  pF3_65WS26
  pF3_65WS27))
  (.node [2487489024,2554596865,2621705217,2688813569,2755921921,11685594625,11752702977,11819811329,11886919681,10939269635,2483552260]
  (.node [4840229895,4907336714,4974445066,5041553418,5108666880,5171839491,5238948356,5306057221,5373166086,5444208129,5507383305,5574497280,5641606145,5708713477,5775820809]
  pF3_65WS28
  pF3_65WS29)
  (.node [16580608514,16643784704,16714565120,16781672451,16845111808,16777741825,16916152320,16979067395,16710632450,16181624836,16248733699,16315842562,16382951425,16446129668,16513241088]
  pF3_65WS30
  pF3_65WS31)))))
set_option maxHeartbeats 16000000 in
theorem pF3_65_valid : checkPTreeFin3 6 5 pF3_65Table pF3_65Table pF3_65WTree = true :=
  (checkPTreeFin3_node2 (by rfl) (checkPTreeFin3_node2 (by rfl) (checkPTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) pF3_65Shard0_valid pF3_65Shard1_valid pF3_65Shard2_valid pF3_65Shard3_valid pF3_65Shard4_valid pF3_65Shard5_valid pF3_65Shard6_valid pF3_65Shard7_valid) (checkPTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) pF3_65Shard8_valid pF3_65Shard9_valid pF3_65Shard10_valid pF3_65Shard11_valid pF3_65Shard12_valid pF3_65Shard13_valid pF3_65Shard14_valid pF3_65Shard15_valid)) (checkPTreeFin3_node2 (by rfl) (checkPTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) pF3_65Shard16_valid pF3_65Shard17_valid pF3_65Shard18_valid pF3_65Shard19_valid pF3_65Shard20_valid pF3_65Shard21_valid pF3_65Shard22_valid pF3_65Shard23_valid) (checkPTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) pF3_65Shard24_valid pF3_65Shard25_valid pF3_65Shard26_valid pF3_65Shard27_valid pF3_65Shard28_valid pF3_65Shard29_valid pF3_65Shard30_valid pF3_65Shard31_valid)))

def nwF3_65WTree : BinTree (List ℕ) :=
  (.node [0]
  nwF3_65WS0
  nwF3_65WS1)
set_option maxHeartbeats 16000000 in
theorem nwF3_65_valid : checkNonWTreeFin3 6 5 nwF3_65Table nwF3_65Table nwF3_65WTree = true :=
  (checkNonWTreeFin3_node2 (by rfl) nwF3_65Shard0_valid nwF3_65Shard1_valid)

private theorem cap1_6_5_00 : cap1 6 5 0 0 = 251 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(6, 5)`, `n = 1..20` (`DDDDDDDDDDDNPNNNPNNN`). -/
theorem fin3_misere_6_5_le_20 :
    Misere3Draw 6 5 ([] : List (Fin 1)) ∧
    Misere3Draw 6 5 ([] : List (Fin 2)) ∧
    Misere3Draw 6 5 ([] : List (Fin 3)) ∧
    Misere3Draw 6 5 ([] : List (Fin 4)) ∧
    Misere3Draw 6 5 ([] : List (Fin 5)) ∧
    Misere3Draw 6 5 ([] : List (Fin 6)) ∧
    Misere3Draw 6 5 ([] : List (Fin 7)) ∧
    Misere3Draw 6 5 ([] : List (Fin 8)) ∧
    Misere3Draw 6 5 ([] : List (Fin 9)) ∧
    Misere3Draw 6 5 ([] : List (Fin 10)) ∧
    Misere3Draw 6 5 ([] : List (Fin 11)) ∧
    Misere3Win 6 5 ([] : List (Fin 12)) ∧
    Misere3Loss 6 5 ([] : List (Fin 13)) ∧
    Misere3Win 6 5 ([] : List (Fin 14)) ∧
    Misere3Win 6 5 ([] : List (Fin 15)) ∧
    Misere3Win 6 5 ([] : List (Fin 16)) ∧
    Misere3Loss 6 5 ([] : List (Fin 17)) ∧
    Misere3Win 6 5 ([] : List (Fin 18)) ∧
    Misere3Win 6 5 ([] : List (Fin 19)) ∧
    Misere3Win 6 5 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_65_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 1) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 738197505) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_65_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 2) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 805306370) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_65_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 3) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 872415235) (by rfl),
   nonWFin3_draw (α := Fin 4) (by omega) (by omega) nwF3_65_valid List.nodup_nil (idx := 3) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 4) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 939524100) (by rfl),
   nonWFin3_draw (α := Fin 5) (by omega) (by omega) nwF3_65_valid List.nodup_nil (idx := 4) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 5) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h) (w := 1006632965) (by rfl),
   nonWFin3_draw (α := Fin 6) (by omega) (by omega) nwF3_65_valid List.nodup_nil (idx := 5) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 6) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 1073741830) (by rfl),
   nonWFin3_draw (α := Fin 7) (by omega) (by omega) nwF3_65_valid List.nodup_nil (idx := 6) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 7) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h) (w := 1140850695) (by rfl),
   nonWFin3_draw (α := Fin 8) (by omega) (by omega) nwF3_65_valid List.nodup_nil (idx := 7) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 8) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h) (w := 1207959560) (by rfl),
   nonWFin3_draw (α := Fin 9) (by omega) (by omega) nwF3_65_valid List.nodup_nil (idx := 8) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 9) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h) (w := 1275068425) (by rfl),
   nonWFin3_draw (α := Fin 10) (by omega) (by omega) nwF3_65_valid List.nodup_nil (idx := 9) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 10) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 1342177290) (by rfl),
   nonWFin3_draw (α := Fin 11) (by omega) (by omega) nwF3_65_valid List.nodup_nil (idx := 10) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 11) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h) (w := 1409286155) (by rfl),
   pOnlyFin3_win (α := Fin 12) (by omega) (by omega) pF3_65_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 12) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 12)) (false, [((0, 0), 12)]) at h; exact h) (w := 134223360) (by rfl),
   pOnlyFin3_loss (α := Fin 13) (by omega) (by omega) pF3_65_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 13) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 13)) (false, [((0, 0), 13)]) at h; exact h),
   pOnlyFin3_win (α := Fin 14) (by omega) (by omega) pF3_65_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 14) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 14)) (false, [((0, 0), 14)]) at h; exact h) (w := 201326605) (by rfl),
   pOnlyFin3_win (α := Fin 15) (by omega) (by omega) pF3_65_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 15) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 15)) (false, [((0, 0), 15)]) at h; exact h) (w := 268442624) (by rfl),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_65_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 16) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 16)) (false, [((0, 0), 16)]) at h; exact h) (w := 335544335) (by rfl),
   pOnlyFin3_loss (α := Fin 17) (by omega) (by omega) pF3_65_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 17) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 17)) (false, [((0, 0), 17)]) at h; exact h),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_65_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 18) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 18)) (false, [((0, 0), 18)]) at h; exact h) (w := 402654223) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_65_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 19) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 19)) (false, [((0, 0), 19)]) at h; exact h) (w := 469763088) (by rfl),
   pOnlyFin3_win (α := Fin 20) (by omega) (by omega) pF3_65_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 5) (n := 20) (by omega) (by omega) (by omega); rw [cap1_6_5_00] at h; change Matches3 6 5 ([] : List (Fin 20)) (false, [((0, 0), 20)]) at h; exact h) (w := 536871953) (by rfl)⟩

end RunGameZ
