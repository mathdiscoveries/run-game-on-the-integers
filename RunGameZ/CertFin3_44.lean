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

def pF3_44Table : BinTree Fin3State :=
  (.node (false,[((0,0),7)])
  (.node (false,[((1,0),5)])
  (.node (false,[((0,1),1),((1,0),7)])
  (.node (false,[((0,1),1),((1,0),11)])
  (.node (false,[((1,1),3),((2,0),2)])
  (.node (false,[((1,1),3),((2,0),3)])
  (.node (true,[((1,2),1),((2,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),3),((2,0),6)])
  (.node (true,[((1,2),1),((2,1),5)]) .empty .empty)
  .empty))
  (.node (true,[((1,1),2)])
  (.node (false,[((1,1),5),((2,0),2)])
  (.node (false,[((1,2),1),((2,1),4)]) .empty .empty)
  .empty)
  (.node (false,[((0,2),1),((1,2),5),((2,0),4)])
  (.node (false,[((1,2),5),((2,1),5)]) .empty .empty)
  .empty)))
  (.node (false,[((0,1),1),((1,0),15)])
  (.node (false,[((0,1),5)])
  (.node (false,[((0,2),1),((2,1),5)])
  (.node (false,[((1,2),1),((2,1),3)]) .empty .empty)
  .empty)
  (.node (false,[((0,2),1),((1,2),5),((2,0),3)])
  (.node (false,[((1,2),5),((2,1),3)]) .empty .empty)
  .empty))
  (.node (true,[((0,1),1),((1,1),1)])
  (.node (false,[((1,1),4),((2,0),4)])
  (.node (true,[((1,2),1),((2,1),4)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),5),((2,0),7)]) .empty .empty))))
  (.node (false,[((0,1),1),((1,0),9)])
  (.node (false,[((0,1),1),((1,0),13)])
  (.node (false,[((1,1),2),((1,0),3)])
  (.node (false,[((1,1),4),((2,0),2)])
  (.node (true,[((1,2),1),((1,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),4),((2,0),5)])
  (.node (false,[((1,2),5),((2,1),2)]) .empty .empty)
  .empty))
  (.node (false,[((1,2),1),((2,1),2)])
  (.node (false,[((1,1),3),((2,0),5)])
  (.node (true,[((1,2),2),((2,1),2)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),5),((2,0),6)]) .empty .empty)))
  (.node (false,[((0,1),1),((1,0),17)])
  (.node (true,[])
  (.node (false,[((0,2),1),((1,2),1),((2,0),5)])
  (.node (false,[((1,2),3),((2,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),4),((2,0),6)])
  (.node (false,[((1,2),5),((2,1),4)]) .empty .empty)
  .empty))
  (.node (false,[((0,2),1),((1,2),1),((2,1),2),((2,0),1)])
  (.node (false,[((0,2),1),((1,2),5),((2,0),2)])
  (.node (true,[((1,2),4),((2,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((0,2),1),((1,2),5),((2,0),7)]) .empty .empty)))))
  (.node (false,[((0,1),1),((1,0),6)])
  (.node (false,[((0,1),1),((1,0),8)])
  (.node (false,[((0,1),1),((1,0),12)])
  (.node (false,[((0,1),2),((1,1),3)])
  (.node (false,[((0,2),1),((1,2),1),((2,0),4)])
  (.node (false,[((0,2),1),((2,1),2)]) .empty .empty)
  .empty)
  (.node (false,[((0,2),1),((1,2),1),((2,0),7)])
  (.node (true,[((1,2),5),((2,1),1)]) .empty .empty)
  .empty))
  (.node (false,[((1,2),2),((2,0),1)])
  (.node (false,[((0,2),1),((1,2),1),((2,1),4),((2,0),1)])
  (.node (true,[((1,2),3),((2,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),4),((2,0),7)])
  (.node (true,[((1,2),5),((2,1),5)]) .empty .empty)
  .empty)))
  (.node (false,[((0,1),1),((1,0),16)])
  (.node (false,[((0,2),2),((1,1),3)])
  (.node (false,[((1,1),3),((2,0),4)])
  (.node (true,[((1,2),1),((2,1),2)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),3),((2,0),7)])
  (.node (true,[((1,2),5),((2,1),3)]) .empty .empty)
  .empty))
  (.node (false,[((0,2),1),((1,2),1),((2,0),3)])
  (.node (false,[((1,1),5),((2,0),3)])
  (.node (false,[((1,2),1),((2,1),5)]) .empty .empty)
  .empty)
  (.node (false,[((0,2),1),((1,2),5),((2,0),6)]) .empty .empty))))
  (.node (false,[((0,1),1),((1,0),10)])
  (.node (false,[((0,1),1),((1,0),14)])
  (.node (false,[((1,1),3),((1,0),2)])
  (.node (false,[((0,2),1),((1,2),1),((2,1),3),((2,0),1)])
  (.node (true,[((1,2),2),((2,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),5),((2,0),4)])
  (.node (true,[((1,2),5),((2,1),2)]) .empty .empty)
  .empty))
  (.node (true,[((0,1),1),((2,1),1)])
  (.node (false,[((0,2),1),((1,2),1),((2,0),6)])
  (.node (false,[((1,2),4),((2,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((0,2),1),((1,2),5),((2,0),5)]) .empty .empty)))
  (.node (false,[((0,1),1),((1,0),18)])
  (.node (true,[((1,1),1),((2,1),1)])
  (.node (false,[((1,1),4),((2,0),3)])
  (.node (true,[((1,2),1),((2,1),3)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),5),((2,0),5)])
  (.node (true,[((1,2),5),((2,1),4)]) .empty .empty)
  .empty))
  (.node (false,[((0,2),1),((2,1),4)])
  (.node (false,[((0,2),1),((1,2),1),((2,1),5),((2,0),1)])
  (.node (false,[((1,2),5),((2,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,2),2),((2,1),1)]) .empty .empty))))))
def pF3_44WTree : BinTree (List ℕ) :=
  (.node [1010828802,67371008,1077937664,1141112834,1208221699,1279262720,1342440451]
  (.node [1417674753,1484784129,1551892481,1615070208,1682178562]
  (.node [2084570627,1753219585,1820327937,2151940608,2080636928,2214854656,2286158339,2353266693]
  (.node [3493856775,1753219585,1820327937,3225682432,3489923072,3557031936,3624140800,3695446528,3427011072,3024357888,3091464709,2353266693]
  (.node [1417936897,1686110720,4169138688,4232315393,1682178561]
  (.node [1417936897,4236247041,4437574145,4232315393,4433642496,4500750849]
  (.node [1417936896,1414004736] .empty .empty)
  .empty)
  (.node [1417936897,4236247041,4437574145,4232315393,4567859713,4702077441,5037621761,5306057217,5104730625]
  (.node [1417936897,1414004736,1418199040,1418199041,1418199041] .empty .empty)
  .empty))
  (.node [1417936896,1414004736]
  (.node [1417936897,4706009089,4907335681,4840226817,4974445056,4702077443,4769186307]
  (.node [1417936897,1414004736,1418199040,1418199041,1418199041] .empty .empty)
  .empty)
  (.node [5377098241,1418199041,1418199041,1418199040,1417674753,1414005248,5369233408,5503451136,5570560000]
  (.node [1418199041,1418199041,1418199041,1418199040,1417936897,1414005248,1418199040,1418199041,1418199041,1418199041] .empty .empty)
  .empty)))
  (.node [3493856775,1753219585,1820327937,3225682432,3489923072,3758358528,3959685120,4098099712,4098099712,4030990848,3896773120,3695446528,3427011072,3024357888,3091464709,2353266693]
  (.node [1682178562,4299423746,1544028672,4362600961,1409810944]
  (.node [1417936897,1409810432,1418199040,1418199041,1418199041,1418199041]
  (.node [1417936897,1414004736,1418199040,1418199041] .empty .empty)
  .empty)
  (.node [5377098241,1418199041,1418199041,1418199040,1417674753,1414005248,5369233408,5436342272]
  (.node [1418199041,1418199041,1418199041,1418199040,1417936897,1414005248,1418199040,1418199041] .empty .empty)
  .empty))
  (.node [1413742592,1409810432]
  (.node [1417936897,4571791361,4437573633,4840227329,4567859714,4702077442,5037621762,5104730626]
  (.node [1417936897,1414004736,1418199040,1418199041,1418199041] .empty .empty)
  .empty)
  (.node [1417936897,4706009089,4907335681,4840226817,5175771649,4702077443,5037621763,5306057219,5306057219,5306057219,5306057219,5104730627] .empty .empty))))
  (.node [2755659269,1753219585,1820327937,2823029248,2751725568,2885943296,2953052160,3024357888,3091464709,2353266693]
  (.node [3493856775,1753219585,1820327937,3225682432,3489923072,3758358528,3959685120,4030990848,3896773120,3695446528,3427011072,3024357888,3091464709,2353266693]
  (.node [1417936896,4236247553,1551892481,1615070208,1682178562]
  (.node [1417936897,4571791361,4437573633,4638900736,4567859714,4500750850]
  (.node [1417936896,1414004736] .empty .empty)
  .empty)
  (.node [1417936897,4571791361,4437573633,4840227329,4567859714,4702077442,5037621762,5306057218,5104730626]
  (.node [1418199041,1418199041,1418199041,1418199040,1417936897,1414005248,1418199040] .empty .empty)
  .empty))
  (.node [1417936897,1414004736,1418199040]
  (.node [1417936897,4236247041,4437574145,4232315393,4567859713,4702077441,5037621761,5104730625]
  (.node [1418199040,1417936897,1414005248,1418199040] .empty .empty)
  .empty)
  (.node [1417936897,4706009089,4907335681,4840226817,5175771649,4702077443,5037621763,5306057219,5306057219,5306057219,5104730627] .empty .empty)))
  (.node [3493856775,1753219585,1820327937,3225682432,3489923072,3758358528,3959685120,4098099712,4098099712,4098099712,4098099712,4030990848,3896773120,3695446528,3427011072,3024357888,3091464709,2353266693]
  (.node []
  (.node [4236247553,1417674753,1414004736,4228382720,4563927040,4698144768,4765253632]
  (.node [1418199041,1418199040,1417936896,1414005248] .empty .empty)
  .empty)
  (.node [1417936897,4571791361,4437573633,4840227329,4567859714,4702077442,5037621762,5306057218,5306057218,5104730626]
  (.node [1418199041,1418199041,1418199041,1418199040,1417936897,1414005248,1418199040,1418199041,1418199041] .empty .empty)
  .empty))
  (.node [1686110208,1417936897,1414004736,1418199040,1678245888]
  (.node [5242880512,1418199041,1418199041,1418199040,1417674753,1414005248,5235015680]
  (.node [1418199041,1418199041,1418199040,1417936896,1414005248] .empty .empty)
  .empty)
  (.node [5377098241,1418199041,1418199041,1418199040,1417674753,1414005248,5369233408,5503451136,5637668864,5771886592,5906104320,5838995456] .empty .empty)))))
  (.node [1010828802,1753219585,1820327937,1883505152,1006895104,1950614018,2017722372]
  (.node [2420114948,1753219585,1820327937,2487484928,2416181248,2550398976,2617507840,2688811524,2353266693]
  (.node [3493856775,1753219585,1820327937,3225682432,3489923072,3758358528,3825467392,3896773120,3695446528,3427011072,3024357888,3091464709,2353266693]
  (.node [1682178562,4299423746,1678245889,4161273857,1414005248]
  (.node [4236247553,1417674753,1414004736,4228382720,4563927040,4496818176]
  (.node [1417936897,1409810432,1418199040] .empty .empty)
  .empty)
  (.node [4236247553,1417674753,1414004736,4228382720,4563927040,4698144768,5033689088,5302124544,5100797952]
  (.node [1418199041,1418199041,1418199040,1417936896,1414005248] .empty .empty)
  .empty))
  (.node [1418199040,1417674752,1414005248]
  (.node [4773117952,1417936897,1414004736,1418199040,1418199041,1418199041,4765253632]
  (.node [1418199041,1418199040,1417936896,1414005248] .empty .empty)
  .empty)
  (.node [1417936897,4571791361,4437573633,4840227329,4567859714,4702077442,5037621762,5306057218,5306057218,5306057218,5104730626]
  (.node [1418199041,1418199041,1418199040,1417936897,1414005248,1418199040,1418199041,1418199041] .empty .empty)
  .empty)))
  (.node [3493856775,1753219585,1820327937,3225682432,3489923072,3758358528,3959685120,4098099712,4098099712,4098099712,4030990848,3896773120,3695446528,3427011072,3024357888,3091464709,2353266693]
  (.node [1682178050,4232315393,1678245889,4161273857,1414005248]
  (.node [1417936897,4236247041,4437574145,4232315393,4567859713,4702077441,4769186305]
  (.node [1417936897,1414004736,1418199040] .empty .empty)
  .empty)
  (.node [1417936897,4236247041,4437574145,4232315393,4567859713,4702077441,5037621761,5306057217,5306057217,5104730625]
  (.node [1418199041,1418199041,1418199040,1417936897,1414005248,1418199040,1418199041] .empty .empty)
  .empty))
  (.node [4236247553,1417674753,1414004736,4228382720,1678245888]
  (.node [1417936897,4706009089,4907335681,4840226817,5175771649,4702077443,5037621763,5104730627]
  (.node [1417936897,1414004736,1418199040,1418199041,1418199041,1418199041] .empty .empty)
  .empty)
  (.node [5377098241,1418199041,1418199041,1418199040,1417674753,1414005248,5369233408,5503451136,5637668864,5771886592,5838995456] .empty .empty))))
  (.node [3158312454,1753219585,1820327937,3225682432,3154378752,3288596480,3355705344,3427011072,3024357888,3091464709,2353266693]
  (.node [3493856775,1753219585,1820327937,3225682432,3489923072,3758358528,3959685120,4098099712,4030990848,3896773120,3695446528,3427011072,3024357888,3091464709,2353266693]
  (.node [1417936897,4236247041,4169138688,1615070208,1682178562]
  (.node [4504682496,1417936897,1414004736,1418199040,1418199041,4496818176]
  (.node [1418199040,1417936896,1414005248] .empty .empty)
  .empty)
  (.node [1417936897,4706009089,4907335681,4840226817,5175771649,4702077443,5037621763,5306057219,5104730627]
  (.node [1418199041,1418199041,1418199040,1417936897,1414005248,1418199040] .empty .empty)
  .empty))
  (.node [1417936896,1409810432]
  (.node [4236247553,1417674753,1414004736,4228382720,4563927040,4698144768,5033689088,5100797952]
  (.node [1418199041,1418199041,1418199040,1417936896,1414005248] .empty .empty)
  .empty)
  (.node [5377098241,1418199041,1418199041,1418199040,1417674753,1414005248,5369233408,5503451136,5637668864,5704777728] .empty .empty)))
  (.node [3493856775,1753219585,1820327937,3225682432,3489923072,3758358528,3959685120,4098099712,4098099712,4098099712,4098099712,4098099712,4030990848,3896773120,3695446528,3427011072,3024357888,3091464709,2353266693]
  (.node [1417936896,1414004736]
  (.node [1417936897,4571791361,4437573633,4840227329,4567859714,4702077442,4769186306]
  (.node [1417936897,1414004736,1418199040,1418199041] .empty .empty)
  .empty)
  (.node [1417936897,4706009089,4907335681,4840226817,5175771649,4702077443,5037621763,5306057219,5306057219,5104730627]
  (.node [1418199041,1418199041,1418199040,1417936897,1414005248,1418199040,1418199041,1418199041] .empty .empty)
  .empty))
  (.node [1417936897,1409810432,1418199040,1418199041,1418199041]
  (.node [5108662272,1417936897,1414004736,1418199040,1418199041,1418199041,5100797952]
  (.node [1418199041,1418199041,1418199041,1418199040,1417936896,1414005248] .empty .empty)
  .empty)
  (.node [1418199040,1417936896,1414005248] .empty .empty))))))
set_option maxHeartbeats 16000000 in
theorem pF3_44_valid : checkPTreeFin3 4 4 pF3_44Table pF3_44Table pF3_44WTree = true :=
  by rfl

def nwF3_44Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  (.node (false,[((0,0),2)])
  (.node (false,[((0,0),4)])
  (.node (false,[((1,0),2)])
  (.node (false,[((1,1),1),((1,0),2)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),1)])
  (.node (false,[((1,1),1),((2,1),1)]) .empty .empty)
  .empty))
  (.node (false,[])
  (.node (false,[((1,0),4)])
  (.node (false,[((2,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),1),((1,0),1)]) .empty .empty)))
  (.node (false,[((0,0),3)])
  (.node (false,[((0,0),5)])
  (.node (false,[((1,0),3)])
  (.node (false,[((1,1),2),((1,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),2)])
  (.node (false,[((1,2),1),((2,1),1)]) .empty .empty)
  .empty))
  (.node (false,[((1,0),1)])
  (.node (false,[((2,0),1)])
  (.node (true,[]) .empty .empty)
  .empty)
  (.node (false,[((1,1),3)]) .empty .empty))))
def nwF3_44WTree : BinTree (List ℕ) :=
  (.node [0]
  (.node [339738625,335806465]
  (.node [809501697,470024193,872677378,805568515]
  (.node [343932929,340000769]
  (.node [1216348162,675545089,1145307138] .empty .empty)
  .empty)
  (.node [0]
  (.node [344195073,340262913] .empty .empty)
  .empty))
  (.node []
  (.node [1216348162,1283457537,813694977,1346634242]
  (.node [0] .empty .empty)
  .empty)
  (.node [343932929,340000769] .empty .empty)))
  (.node [675282946,402915329,738459650]
  (.node [943719937,537133057,1006895106,1074003971,939786244]
  (.node [1149239809,675545089,1145307138]
  (.node [1216610305,675807233,1145307138] .empty .empty)
  .empty)
  (.node [344195073,340262913]
  (.node [344195073,340262913] .empty .empty)
  .empty))
  (.node [0]
  (.node [0]
  (.node [] .empty .empty)
  .empty)
  (.node [1216610306,1145569281,1212678657] .empty .empty))))
set_option maxHeartbeats 16000000 in
theorem nwF3_44_valid : checkNonWTreeFin3 4 4 nwF3_44Table nwF3_44Table nwF3_44WTree = true :=
  by rfl

private theorem cap1_4_4_00 : cap1 4 4 0 0 = 39 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(4, 4)`, `n = 1..20` (`DDDDDNPNNNNNNNNNNNNN`). -/
theorem fin3_misere_4_4_le_20 :
    Misere3Draw 4 4 ([] : List (Fin 1)) ∧
    Misere3Draw 4 4 ([] : List (Fin 2)) ∧
    Misere3Draw 4 4 ([] : List (Fin 3)) ∧
    Misere3Draw 4 4 ([] : List (Fin 4)) ∧
    Misere3Draw 4 4 ([] : List (Fin 5)) ∧
    Misere3Win 4 4 ([] : List (Fin 6)) ∧
    Misere3Loss 4 4 ([] : List (Fin 7)) ∧
    Misere3Win 4 4 ([] : List (Fin 8)) ∧
    Misere3Win 4 4 ([] : List (Fin 9)) ∧
    Misere3Win 4 4 ([] : List (Fin 10)) ∧
    Misere3Win 4 4 ([] : List (Fin 11)) ∧
    Misere3Win 4 4 ([] : List (Fin 12)) ∧
    Misere3Win 4 4 ([] : List (Fin 13)) ∧
    Misere3Win 4 4 ([] : List (Fin 14)) ∧
    Misere3Win 4 4 ([] : List (Fin 15)) ∧
    Misere3Win 4 4 ([] : List (Fin 16)) ∧
    Misere3Win 4 4 ([] : List (Fin 17)) ∧
    Misere3Win 4 4 ([] : List (Fin 18)) ∧
    Misere3Win 4 4 ([] : List (Fin 19)) ∧
    Misere3Win 4 4 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_44_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 1) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 335544321) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_44_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 2) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 402653186) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_44_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 3) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 469762051) (by rfl),
   nonWFin3_draw (α := Fin 4) (by omega) (by omega) nwF3_44_valid List.nodup_nil (idx := 3) rfl (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 4) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 536870916) (by rfl),
   nonWFin3_draw (α := Fin 5) (by omega) (by omega) nwF3_44_valid List.nodup_nil (idx := 4) rfl (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 5) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h) (w := 603979781) (by rfl),
   pOnlyFin3_win (α := Fin 6) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 6) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 67108869) (by rfl),
   pOnlyFin3_loss (α := Fin 7) (by omega) (by omega) pF3_44_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 7) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h),
   pOnlyFin3_win (α := Fin 8) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 8) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h) (w := 134218246) (by rfl),
   pOnlyFin3_win (α := Fin 9) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 9) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h) (w := 201327111) (by rfl),
   pOnlyFin3_win (α := Fin 10) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 10) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 268435976) (by rfl),
   pOnlyFin3_win (α := Fin 11) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 11) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h) (w := 335544841) (by rfl),
   pOnlyFin3_win (α := Fin 12) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 12) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 12)) (false, [((0, 0), 12)]) at h; exact h) (w := 402653706) (by rfl),
   pOnlyFin3_win (α := Fin 13) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 13) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 13)) (false, [((0, 0), 13)]) at h; exact h) (w := 469762571) (by rfl),
   pOnlyFin3_win (α := Fin 14) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 14) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 14)) (false, [((0, 0), 14)]) at h; exact h) (w := 536871436) (by rfl),
   pOnlyFin3_win (α := Fin 15) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 15) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 15)) (false, [((0, 0), 15)]) at h; exact h) (w := 603980301) (by rfl),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 16) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 16)) (false, [((0, 0), 16)]) at h; exact h) (w := 671089166) (by rfl),
   pOnlyFin3_win (α := Fin 17) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 17) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 17)) (false, [((0, 0), 17)]) at h; exact h) (w := 738198031) (by rfl),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 18) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 18)) (false, [((0, 0), 18)]) at h; exact h) (w := 805306896) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 19) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 19)) (false, [((0, 0), 19)]) at h; exact h) (w := 872415761) (by rfl),
   pOnlyFin3_win (α := Fin 20) (by omega) (by omega) pF3_44_valid List.nodup_nil (by have h := matches3_nil_fin (a := 4) (d := 4) (n := 20) (by omega) (by omega) (by omega); rw [cap1_4_4_00] at h; change Matches3 4 4 ([] : List (Fin 20)) (false, [((0, 0), 20)]) at h; exact h) (w := 939524626) (by rfl)⟩

end RunGameZ
