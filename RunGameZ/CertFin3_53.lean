/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.FiniteTable3Val

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_53Table : BinTree Fin3State :=
  (.node (false,[((0,0),7)])
  (.node (false,[((0,0),8)])
  (.node (false,[((1,0),5)])
  (.node (false,[((0,1),3),((1,0),9)])
  (.node (true,[((1,0),2)])
  (.node (true,[((1,1),2),((2,0),5)])
  (.node (false,[((1,1),1),((3,0),3)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),7),((2,0),4)])
  (.node (true,[((2,1),4),((3,0),2)]) .empty .empty)
  .empty))
  (.node (false,[((0,1),2),((2,0),5)])
  (.node (true,[((1,1),4),((2,0),5)])
  (.node (true,[((2,1),3),((3,0),2)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),3),((2,0),8)])
  (.node (true,[((2,1),4),((3,0),5)]) .empty .empty)
  .empty)))
  (.node (false,[((0,1),9),((1,0),6)])
  (.node (false,[((0,1),1),((1,1),1),((2,0),4)])
  (.node (true,[((1,1),2),((2,0),6)])
  (.node (true,[((2,1),1),((3,0),3)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),4),((2,0),6)])
  (.node (true,[((2,1),5),((3,0),2)]) .empty .empty)
  .empty))
  (.node (true,[((2,1),1),((2,0),1)])
  (.node (true,[((1,1),7),((2,0),3)])
  (.node (true,[((2,1),5),((3,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),1),((3,0),1)]) .empty .empty))))
  (.node (false,[((0,1),3),((1,0),7)])
  (.node (false,[((0,1),3),((1,0),11)])
  (.node (true,[])
  (.node (false,[((1,1),2),((2,0),7)])
  (.node (false,[((2,1),1),((3,0),4)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),2),((2,0),9)])
  (.node (true,[((2,1),3),((3,0),4)]) .empty .empty)
  .empty))
  (.node (false,[((1,1),1),((3,0),2)])
  (.node (true,[((1,1),2),((2,0),7)])
  (.node (true,[((2,1),1),((3,0),4)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),5),((2,0),6)])
  (.node (false,[((2,1),5),((3,0),5)]) .empty .empty)
  .empty)))
  (.node (true,[((1,0),4)])
  (.node (false,[((1,1),2),((2,0),5)])
  (.node (true,[((1,1),4),((2,0),3)])
  (.node (false,[((1,1),1),((3,0),4)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),2),((2,0),11)])
  (.node (true,[((2,1),4),((3,0),4)]) .empty .empty)
  .empty))
  (.node (true,[((1,1),2),((2,0),3)])
  (.node (true,[((1,1),2),((2,0),8)])
  (.node (true,[((2,1),2),((3,0),4)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),1),((3,0),2)]) .empty .empty)))))
  (.node (false,[((0,0),9)])
  (.node (false,[((0,1),3),((1,0),6)])
  (.node (false,[((0,1),3),((1,0),10)])
  (.node (true,[((1,1),1),((1,0),1)])
  (.node (true,[((1,1),3),((2,0),3)])
  (.node (true,[((1,1),1),((3,0),2)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),2),((2,0),10)])
  (.node (true,[((2,1),2),((3,0),5)]) .empty .empty)
  .empty))
  (.node (false,[((2,1),1),((3,0),2)])
  (.node (false,[((1,1),2),((2,0),8)])
  (.node (false,[((2,1),1),((3,0),5)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),4),((2,0),7)])
  (.node (true,[((2,1),5),((3,0),4)]) .empty .empty)
  .empty)))
  (.node (false,[((1,1),2),((2,0),3)])
  (.node (true,[((1,0),5)])
  (.node (true,[((1,1),3),((2,0),4)])
  (.node (true,[((2,1),3),((3,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),5),((2,0),5)])
  (.node (true,[((2,1),3),((3,0),5)]) .empty .empty)
  .empty))
  (.node (true,[((1,1),2),((2,0),4)])
  (.node (false,[((1,1),2),((2,0),9)])
  (.node (true,[((2,1),1),((3,0),5)]) .empty .empty)
  .empty)
  (.node (false,[((2,1),1),((3,0),3)]) .empty .empty))))
  (.node (false,[((0,1),3),((1,0),8)])
  (.node (false,[((0,1),3),((1,0),12)])
  (.node (false,[((1,1),2),((2,0),4)])
  (.node (true,[((1,1),3),((2,0),5)])
  (.node (true,[((2,1),2),((3,0),2)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),3),((2,0),7)])
  (.node (true,[((2,1),4),((3,0),3)]) .empty .empty)
  .empty))
  (.node (true,[((2,0),2)])
  (.node (true,[((1,1),4),((2,0),4)])
  (.node (true,[((2,1),2),((3,0),3)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),6),((2,0),5)]) .empty .empty)))
  (.node (true,[((1,1),1),((1,0),3)])
  (.node (false,[((0,1),1),((1,1),1),((2,0),5)])
  (.node (false,[((1,1),7),((2,0),3)])
  (.node (false,[((2,1),5),((3,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),2),((2,0),10)])
  (.node (true,[((2,1),5),((3,0),3)]) .empty .empty)
  .empty))
  (.node (false,[((1,1),2),((2,0),6)])
  (.node (true,[((1,1),3),((2,0),6)])
  (.node (true,[((2,1),3),((3,0),3)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),2),((3,0),1)]) .empty .empty))))))
def pF3_53WTree : BinTree (List ℕ) :=
  (.node [809501699,201588736,872677888,939786753,1006895616,1074004481,1141113344]
  (.node [1212154884,1279263236,1342439936,872677888,939786753,1006895616,1074004481,1141113344]
  (.node [1619001858,1686110210,1749287424,1816396289,1145307648]
  (.node [2554333699,2621441541,2353005574,2684616706,2751726081,2349072896,2617508353,2818834944,2550398978,1749287424,1816396289,1145307648]
  (.node [1149239296,1145307136]
  (.node [4907335684,4504683011,4903403521,4970512385,4769185793,4567859712,1149501952]
  (.node [1153433601,1145307136,1153695744,1153695745] .empty .empty)
  .empty)
  (.node [4706010113,5779750915,5511315459,5242880003,4974444547,4504682499,4102029826,5775819269,5574492677,4702076933,1149501952]
  (.node [1153695745,1153695745,1153695744,1153433601,1149501952,1153695744] .empty .empty)
  .empty))
  (.node [4638900228,4504683011,4630773761,4496556544,4429447680,4563665408,1149501952]
  (.node [5041554945,5175771140,4907335684,4504683011,5171839490,5238948354,5306057218,5037621251,1149501952]
  (.node [1153695745,1153695744,1153433601,1149501952,1153695744] .empty .empty)
  .empty)
  (.node [5377097733,5108662277,5108662789,5373165570,5641601026,5842927618,5910036482,5775818754,5574492162,5037621250,1149501952]
  (.node [1153695745,1153695745,1153695744,1153433601,1149501952,1153695744,1153695745,1153695745] .empty .empty)
  .empty)))
  (.node [3158311428,2889876483,3896508421,3493855237,2621440005,2285895685,2084569093,1883243012,1950352387,3892576774,3154378759,2550398983,1749287424,1816396289,1145307648]
  (.node [4236247043,4102029826,4228120576,4098097152,4165206016,1149501952]
  (.node [5108662277,4907336196,5104730113,5171838977,5238947841,5306056705,5037621249,1149501952]
  (.node [1153433601,1149501440,1153695744,1153695745] .empty .empty)
  .empty)
  (.node [5645533189,5377097733,5108662277,4907336196,5641601027,5708709891,5775818755,5574492163,5037621251,1149501952]
  (.node [1153695745,1153695745,1153695744,1153433601,1149501952,1153695744] .empty .empty)
  .empty))
  (.node [1153433600,1149501440]
  (.node [5578424322,5309988866,4773117954,4437573634,4102029314,3967812097,5574492165,5037621253,1149501952]
  (.node [1153695745,1153695745,1153695744,1153433600,1149501952] .empty .empty)
  .empty)
  (.node [1153433600,1149501440] .empty .empty))))
  (.node [2017460230,2084569605,1883243524,2013528066,2080637441,1879310848,2147746304,1749287424,1816396289,1145307648]
  (.node [3158313988,2889879043,3024094216,3221487618,3288596993,3020161536,3355705856,3422814720,3489923584,3154378754,2550398978,1749287424,1816396289,1145307648]
  (.node []
  (.node [4840226821,5041555969,4836294657,5104730624,5171839488,5238948352,5306057216,4702076929,1149501952]
  (.node [1153433601,1149501440,1153695744,1153695745,1153695745] .empty .empty)
  .empty)
  (.node [5108662277,5108662789,5104730113,5373165569,5641601025,5842927617,5910036481,5775818753,5574492161,5037621249,1149501952]
  (.node [1153695745,1153695744,1153433601,1149501952,1153695744,1153695745,1153695745] .empty .empty)
  .empty))
  (.node [1153433601,1145307136,1153695744]
  (.node [5108662277,5108662789,5104730113,5373165569,5440274433,5507383297,5574492161,5037621249,1149501952]
  (.node [1153433601,1149501440,1153695744,1153695745,1153695745] .empty .empty)
  .empty)
  (.node [5846859781,5645533189,5377097733,5108662277,4907336196,5842927620,5910036484,5775818756,5574492164,5037621252,1149501952]
  (.node [1153695745,1153695745,1153695745,1153695744,1153433601,1149501952,1153695744,1153695745,1153695745,1153695745] .empty .empty)
  .empty)))
  (.node [3967812097,1749286912,1816395777,1145307648]
  (.node [4370464772,4437574658,4366532609,4500750848,4433641984,4567859712,1149501952]
  (.node [4773117954,4437573634,4102029314,3967812097,4769185795,4567859714,1149501952]
  (.node [1153433601,1145307136,1153695744,1153695745,1153695745] .empty .empty)
  .empty)
  (.node [4840226821,5108662789,4836294657,5104730624,5373166080,5641601536,5842928128,5977145345,5910036992,5775819264,5574492672,4702076929,1149501952]
  (.node [1153695745,1153695745,1153695744,1153433601,1149501952,1153695744,1153695745,1153695745] .empty .empty)
  .empty))
  (.node [4102029314,3967812097,4098097153,4165206017,1149501952]
  (.node [5108662277,5108662789,5104730113,5373165569,5641601025,5708709889,5775818753,5574492161,5037621249,1149501952]
  (.node [1153695744,1153433601,1149501952,1153695744,1153695745,1153695745] .empty .empty)
  .empty)
  (.node [1153433601,1149501440,1153695744] .empty .empty)))))
  (.node [1413481477,1480589829,1547698181,1342439936,872677888,939786753,1006895616,1074004481,1141113344]
  (.node [1413480453,1883243012,1950352387,1409548290,1879310849,1946419712,1749287424,1816396289,1145307648]
  (.node [2554334211,2889878531,2755658759,2953052162,3020161537,2751726080,3087270400,2617508352,3154378754,2550398978,1749287424,1816396289,1145307648]
  (.node [1149239296,1145307136]
  (.node [4437573634,4102029314,3967812097,4433641474,4567859202,1149501952]
  (.node [1153433601,1145307136,1153695744] .empty .empty)
  .empty)
  (.node [4840226821,5108662789,4836294657,5104730624,5373166080,5641601536,5842928128,5910036992,5775819264,5574492672,4702076929,1149501952]
  (.node [1153695744,1153433601,1149501952,1153695744,1153695745,1153695745] .empty .empty)
  .empty))
  (.node [1153433601,1149501440,1153695744]
  (.node [4840226821,5108662789,4836294657,5104730624,5373166080,5440274944,5507383808,5574492672,4702076929,1149501952]
  (.node [1153433601,1149501440,1153695744,1153695745,1153695745,1153695745] .empty .empty)
  .empty)
  (.node [5645533189,5377097733,5108662277,5108662789,5641601027,5842927619,5910036483,5775818755,5574492163,5037621251,1149501952]
  (.node [1153695745,1153695745,1153695744,1153433601,1149501952,1153695744,1153695745,1153695745] .empty .empty)
  .empty)))
  (.node [1619001346,3967812097,1615069185,3963879936,1149501952]
  (.node [4102029826,4303355906,1749287424,1816396289,1145307648]
  (.node [4974444547,4504682499,4102029826,4970512386,4769185794,4567859713,1149501952]
  (.node [1153695745,1153695744,1153433600,1149501952] .empty .empty)
  .empty)
  (.node [5712642052,5444206596,5175771140,4907335684,4504683011,5708709892,5775818756,5574492164,5037621252,1149501952]
  (.node [1153695745,1153695744,1153433601,1149501952,1153695744,1153695745,1153695745] .empty .empty)
  .empty))
  (.node [4504682499,4102029826,4500750337,4433641473,4567859201,1149501952]
  (.node [4840226821,5108662789,4836294657,5104730624,5373166080,5641601536,5708710400,5775819264,5574492672,4702076929,1149501952]
  (.node [1153433601,1149501440,1153695744,1153695745,1153695745] .empty .empty)
  .empty)
  (.node [1153433601,1149501440,1153695744,1153695745] .empty .empty))))
  (.node [2218786823,2285896709,2084570117,2214854658,2349072897,2281964033,2416181760,2483290624,1749287424,1816396289,1145307648]
  (.node [3158314500,2889879043,3292529673,3557031938,3624141313,3288596992,3691250176,3758359040,3825467904,3892576768,3154378754,2550398978,1749287424,1816396289,1145307648]
  (.node [4034920451,4102029826,4030988289,4098097664,4165206528,1149501952]
  (.node [5175771140,4907335684,4504683011,5171838978,5238947842,5306056706,5037621250,1149501952]
  (.node [1153695744,1153433601,1149501952,1153695744] .empty .empty)
  .empty)
  (.node [5377097733,5108662277,5108662789,5373165570,5641601026,5708709890,5775818754,5574492162,5037621250,1149501952]
  (.node [1153695745,1153695745,1153695744,1153433601,1149501952,1153695744,1153695745] .empty .empty)
  .empty))
  (.node [1153433600,1149501440]
  (.node [5242880003,4974444547,4504682499,4102029826,5238947843,5306056707,5037621251,1149501952]
  (.node [1153695744,1153433601,1149501952,1153695744,1153695745] .empty .empty)
  .empty)
  (.node [5913968644,5712642052,5444206596,5175771140,4907335684,4504683011,5910036485,5775818757,5574492165,5037621253,1149501952] .empty .empty)))
  (.node [3967812097,1749286912,1816395777,1145307648]
  (.node [4638900228,4504683011,4630773760,4500750336,4433641472,4567859200,1149501952]
  (.node [4706009601,5041553921,5309988866,4773117954,4437573634,4102029314,3967812097,5306057220,4702076933,1149501952]
  (.node [1153695745,1153695745,1153695745,1153695744,1153433600,1149501952] .empty .empty)
  .empty)
  (.node [5108662277,5108662789,5104730113,5373165569,5641601025,5842927617,5842928128,5910036481,5775818753,5574492161,5037621249,1149501952]
  (.node [1153695745,1153695745,1153695744,1153433601,1149501952,1153695744,1153695745] .empty .empty)
  .empty))
  (.node [4706011137,4773119490,4836294657,4903404032,4970512896,4769186304,4702076929,1149501952]
  (.node [5377097733,5108662277,4907336196,5373165570,5440274434,5507383298,5574492162,5037621250,1149501952]
  (.node [1153695745,1153695744,1153433601,1149501952,1153695744,1153695745] .empty .empty)
  .empty)
  (.node [1153695744,1153433600,1149501952] .empty .empty))))))
set_option maxHeartbeats 16000000 in
theorem pF3_53_valid : checkPTreeFin3 5 3 pF3_53Table pF3_53Table pF3_53WTree = true :=
  by rfl

def nwF3_53Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  (.node (false,[((0,0),2)])
  (.node (false,[((0,0),4)])
  (.node (false,[((1,0),2)])
  (.node (true,[((1,0),2)]) .empty .empty)
  .empty)
  (.node (true,[])
  (.node (false,[((2,1),1),((2,0),1)]) .empty .empty)
  .empty))
  (.node (false,[])
  (.node (false,[((1,0),4)])
  (.node (false,[((3,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),1),((1,0),1)]) .empty .empty)))
  (.node (false,[((0,0),3)])
  (.node (false,[((0,0),5)])
  (.node (false,[((1,0),3)])
  (.node (true,[((1,1),1),((1,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((2,0),2)]) .empty .empty))
  (.node (false,[((1,0),1)])
  (.node (false,[((2,0),1)])
  (.node (false,[((2,1),1),((3,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((2,0),3)]) .empty .empty))))
def nwF3_53WTree : BinTree (List ℕ) :=
  (.node [0]
  (.node [339738625,335806465]
  (.node [809500675,470024193,872677378,738460161]
  (.node [343932929,340000769]
  (.node [746586113,742653953] .empty .empty)
  .empty)
  (.node []
  (.node [348127233,344195073] .empty .empty)
  .empty))
  (.node []
  (.node [1216348674,809762817,1279524866,742654465]
  (.node [0] .empty .empty)
  .empty)
  (.node [343932929,340000769] .empty .empty)))
  (.node [675282946,402915329,738460161]
  (.node [943718404,537133057,1006895617,1074004482,738460161]
  (.node [1149239298,675545089,742654465]
  (.node [746586113,742653953] .empty .empty)
  .empty)
  (.node [348127233,344195073] .empty .empty))
  (.node [0]
  (.node [0]
  (.node [348127233,344195073] .empty .empty)
  .empty)
  (.node [750780418,1149501441,746848769] .empty .empty))))
set_option maxHeartbeats 16000000 in
theorem nwF3_53_valid : checkNonWTreeFin3 5 3 nwF3_53Table nwF3_53Table nwF3_53WTree = true :=
  by rfl

private theorem cap1_5_3_00 : cap1 5 3 0 0 = 29 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(5, 3)`, `n = 1..20` (`DDDDDNPPPNNNNNNNNNNN`). -/
theorem fin3_misere_5_3_le_20 :
    Misere3Draw 5 3 ([] : List (Fin 1)) ∧
    Misere3Draw 5 3 ([] : List (Fin 2)) ∧
    Misere3Draw 5 3 ([] : List (Fin 3)) ∧
    Misere3Draw 5 3 ([] : List (Fin 4)) ∧
    Misere3Draw 5 3 ([] : List (Fin 5)) ∧
    Misere3Win 5 3 ([] : List (Fin 6)) ∧
    Misere3Loss 5 3 ([] : List (Fin 7)) ∧
    Misere3Loss 5 3 ([] : List (Fin 8)) ∧
    Misere3Loss 5 3 ([] : List (Fin 9)) ∧
    Misere3Win 5 3 ([] : List (Fin 10)) ∧
    Misere3Win 5 3 ([] : List (Fin 11)) ∧
    Misere3Win 5 3 ([] : List (Fin 12)) ∧
    Misere3Win 5 3 ([] : List (Fin 13)) ∧
    Misere3Win 5 3 ([] : List (Fin 14)) ∧
    Misere3Win 5 3 ([] : List (Fin 15)) ∧
    Misere3Win 5 3 ([] : List (Fin 16)) ∧
    Misere3Win 5 3 ([] : List (Fin 17)) ∧
    Misere3Win 5 3 ([] : List (Fin 18)) ∧
    Misere3Win 5 3 ([] : List (Fin 19)) ∧
    Misere3Win 5 3 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_53_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 1) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 335544321) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_53_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 2) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 402653186) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_53_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 3) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 469762051) (by rfl),
   nonWFin3_draw (α := Fin 4) (by omega) (by omega) nwF3_53_valid List.nodup_nil (idx := 3) rfl (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 4) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 536870916) (by rfl),
   nonWFin3_draw (α := Fin 5) (by omega) (by omega) nwF3_53_valid List.nodup_nil (idx := 4) rfl (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 5) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h) (w := 603979781) (by rfl),
   pOnlyFin3_win (α := Fin 6) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 6) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 201326597) (by rfl),
   pOnlyFin3_loss (α := Fin 7) (by omega) (by omega) pF3_53_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 7) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h),
   pOnlyFin3_loss (α := Fin 8) (by omega) (by omega) pF3_53_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 8) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h),
   pOnlyFin3_loss (α := Fin 9) (by omega) (by omega) pF3_53_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 9) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h),
   pOnlyFin3_win (α := Fin 10) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 10) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 268436998) (by rfl),
   pOnlyFin3_win (α := Fin 11) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 11) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h) (w := 335545863) (by rfl),
   pOnlyFin3_win (α := Fin 12) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 12) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 12)) (false, [((0, 0), 12)]) at h; exact h) (w := 402654728) (by rfl),
   pOnlyFin3_win (α := Fin 13) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 13) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 13)) (false, [((0, 0), 13)]) at h; exact h) (w := 469763593) (by rfl),
   pOnlyFin3_win (α := Fin 14) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 14) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 14)) (false, [((0, 0), 14)]) at h; exact h) (w := 536872458) (by rfl),
   pOnlyFin3_win (α := Fin 15) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 15) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 15)) (false, [((0, 0), 15)]) at h; exact h) (w := 603981323) (by rfl),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 16) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 16)) (false, [((0, 0), 16)]) at h; exact h) (w := 671090188) (by rfl),
   pOnlyFin3_win (α := Fin 17) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 17) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 17)) (false, [((0, 0), 17)]) at h; exact h) (w := 738202118) (by rfl),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 18) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 18)) (false, [((0, 0), 18)]) at h; exact h) (w := 738202118) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 19) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 19)) (false, [((0, 0), 19)]) at h; exact h) (w := 738202118) (by rfl),
   pOnlyFin3_win (α := Fin 20) (by omega) (by omega) pF3_53_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 3) (n := 20) (by omega) (by omega) (by omega); rw [cap1_5_3_00] at h; change Matches3 5 3 ([] : List (Fin 20)) (false, [((0, 0), 20)]) at h; exact h) (w := 738202118) (by rfl)⟩

end RunGameZ
