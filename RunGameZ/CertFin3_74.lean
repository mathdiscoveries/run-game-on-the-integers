/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.FiniteTable3Val
public import RunGameZ.CertFin3_74PTable
public import RunGameZ.CertFin3_74PShard0
public import RunGameZ.CertFin3_74PShard1
public import RunGameZ.CertFin3_74PShard2
public import RunGameZ.CertFin3_74PShard3
public import RunGameZ.CertFin3_74PShard4
public import RunGameZ.CertFin3_74PShard5
public import RunGameZ.CertFin3_74PShard6
public import RunGameZ.CertFin3_74PShard7

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_74WTree : BinTree (List ℕ) :=
  (.node [742395905,809504768,876613120,943721472,1010829824,1077938176,1145046528,1212154880,1279263232,71303168,1342439944]
  (.node [1413742599,1480851462,1544028672,1611137537,1678246400,1745355265,1812464128,1879572993,1946681856]
  (.node [2688811528,2755657728,2819097088,2886205952,2953314817,3020423680,3087532545,3154641408,3221750273,3288859136,3355968001,2751726089]
  pF3_74WS0
  pF3_74WS1)
  (.node [4303357960,4370469889,4437577730,4504686082,4571795456,4638903808,4702079488,4769185798,4836296196,4903405061,4970513926,5037622791,5104730634,5171842565]
  pF3_74WS2
  pF3_74WS3))
  (.node [2021659136,2088766977,2155875329,2222983681,2290092033,2357200385,2424308737,2491417089,2558525441,2621702663,2017722377]
  (.node [3430942727,3494117376,3561226241,3628335106,3695443971,3762552836,3829661701,3900702724,3967811587,4034920450,4098099205,4165206537,4232317957]
  pF3_74WS4
  pF3_74WS5)
  (.node [5238948363,5305794560,5372903424,5440012288,5507121152,2819097088,2886205952,2953314817,3020423680,3087532545,3154641408,3221750273,3288859136,3355968001,5301862924]
  pF3_74WS6
  pF3_74WS7)))
set_option maxHeartbeats 16000000 in
theorem pF3_74_valid : checkPTreeFin3 7 4 pF3_74Table pF3_74Table pF3_74WTree = true :=
  (checkPTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) pF3_74Shard0_valid pF3_74Shard1_valid pF3_74Shard2_valid pF3_74Shard3_valid pF3_74Shard4_valid pF3_74Shard5_valid pF3_74Shard6_valid pF3_74Shard7_valid)

def nwF3_74Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  (.node (false,[((0,0),2)])
  (.node (false,[((0,0),4)])
  (.node (false,[((0,0),8)])
  (.node (false,[((1,0),6)])
  (.node (false,[((1,1),4)])
  (.node (false,[((2,1),4)])
  (.node (false,[((5,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((2,2),1),((2,1),1),((2,0),2)]) .empty .empty))
  (.node (false,[((1,1),2),((1,0),5)])
  (.node (false,[((3,1),2)]) .empty .empty)
  (.node (true,[((2,2),1),((2,1),3)]) .empty .empty)))
  (.node (false,[((2,0),3)])
  (.node (false,[((1,1),1),((1,0),5)])
  (.node (false,[((2,1),2),((2,0),4)])
  (.node (true,[((4,2),1),((4,1),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,0),4)]) .empty .empty))
  (.node (false,[((3,0),2)])
  (.node (true,[((1,2),1),((1,1),1)]) .empty .empty)
  (.node (true,[((3,1),2)]) .empty .empty))))
  (.node (false,[((1,0),2)])
  (.node (false,[((1,1),1)])
  (.node (false,[((1,1),3),((1,0),2)])
  (.node (false,[((2,1),3),((2,0),2)])
  (.node (true,[((4,1),1),((5,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((3,1),1),((3,0),4)]) .empty .empty))
  (.node (false,[((0,1),7)])
  (.node (false,[((3,1),1),((3,0),2)]) .empty .empty)
  (.node (false,[((3,2),1),((3,1),1)]) .empty .empty)))
  (.node (false,[((2,0),4)])
  (.node (false,[((0,1),6)])
  (.node (false,[((4,0),1)])
  (.node (false,[((4,2),1),((4,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,2),1),((2,1),1),((2,0),2)]) .empty .empty))
  (.node (false,[((2,1),3)])
  (.node (false,[((3,1),1),((3,0),3)]) .empty .empty)
  (.node (false,[((3,1),3),((4,0),1)]) .empty .empty)))))
  (.node (false,[((0,0),6)])
  (.node (false,[])
  (.node (false,[((1,0),8)])
  (.node (false,[((1,1),1),((1,0),4)])
  (.node (false,[((2,1),1),((2,0),4)])
  (.node (false,[((4,2),1),((5,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((2,2),1),((2,1),3)]) .empty .empty))
  (.node (false,[((1,1),4),((1,0),3)])
  (.node (false,[((2,2),1),((2,1),1)]) .empty .empty)
  (.node (false,[((4,1),1)]) .empty .empty)))
  (.node (false,[((0,1),3)])
  (.node (false,[((1,1),3),((1,0),3)])
  (.node (false,[((2,1),4),((2,0),2)])
  (.node (false,[((4,1),1),((5,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,2),1),((2,0),3)]) .empty .empty))
  (.node (false,[((3,0),3)])
  (.node (true,[((2,2),1),((2,1),1)]) .empty .empty)
  (.node (false,[((3,1),1),((4,0),3)]) .empty .empty))))
  (.node (false,[((1,0),4)])
  (.node (false,[((0,1),2)])
  (.node (false,[((1,1),5)])
  (.node (false,[((2,1),1),((3,0),5)])
  (.node (false,[((4,2),1),((5,1),2)]) .empty .empty)
  .empty)
  (.node (false,[((3,1),3),((3,0),2)]) .empty .empty))
  (.node (false,[((3,0),1)])
  (.node (true,[((2,0),2)]) .empty .empty)
  (.node (false,[((4,1),1),((4,0),2)]) .empty .empty)))
  (.node (false,[((1,1),2),((1,0),2)])
  (.node (false,[((2,0),7)])
  (.node (true,[]) .empty .empty)
  (.node (true,[((1,2),1),((1,1),3)]) .empty .empty))
  (.node (false,[((2,1),1),((2,0),3)])
  (.node (false,[((3,1),4)]) .empty .empty)
  (.node (false,[((3,2),1),((3,1),1),((3,0),2)]) .empty .empty))))))
  (.node (false,[((0,0),3)])
  (.node (false,[((0,0),5)])
  (.node (false,[((0,0),9)])
  (.node (false,[((1,0),7)])
  (.node (false,[((2,0),5)])
  (.node (false,[((3,0),5)])
  (.node (false,[((4,1),1),((5,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,2),1),((1,1),3)]) .empty .empty))
  (.node (false,[((1,1),3),((1,0),4)])
  (.node (false,[((1,2),1),((1,1),1)]) .empty .empty)
  (.node (false,[((5,0),1)]) .empty .empty)))
  (.node (false,[((1,1),1),((1,0),2)])
  (.node (false,[((1,1),2),((1,0),4)])
  (.node (false,[((2,1),3),((2,0),3)])
  (.node (false,[((3,1),1),((5,1),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),1),((2,0),3)]) .empty .empty))
  (.node (false,[((2,1),2)])
  (.node (true,[((2,1),2)]) .empty .empty)
  (.node (true,[((3,2),1),((3,1),1)]) .empty .empty))))
  (.node (false,[((1,0),3)])
  (.node (false,[((2,0),2)])
  (.node (false,[((0,1),5)])
  (.node (false,[((2,1),5)])
  (.node (true,[((4,1),2)]) .empty .empty)
  .empty)
  (.node (false,[((3,1),2),((3,0),3)]) .empty .empty))
  (.node (false,[((1,1),7)])
  (.node (false,[((3,1),3)]) .empty .empty)
  (.node (false,[((4,1),3)]) .empty .empty)))
  (.node (false,[((1,1),1),((1,0),3)])
  (.node (false,[((1,1),6)])
  (.node (false,[((3,1),1)])
  (.node (false,[((3,2),1),((4,1),1)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),4)]) .empty .empty))
  (.node (false,[((3,0),4)])
  (.node (false,[((3,1),2),((3,0),2)]) .empty .empty)
  (.node (false,[((3,2),1),((3,0),3)]) .empty .empty)))))
  (.node (false,[((0,0),7)])
  (.node (false,[((1,0),1)])
  (.node (false,[((2,0),1)])
  (.node (false,[((1,1),2),((1,0),3)])
  (.node (false,[((2,1),2),((2,0),3)])
  (.node (false,[((4,2),1),((4,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((4,0),5)]) .empty .empty))
  (.node (false,[((1,1),5),((1,0),2)])
  (.node (false,[((4,0),3)]) .empty .empty)
  (.node (false,[((4,1),2)]) .empty .empty)))
  (.node (false,[((1,1),3)])
  (.node (false,[((1,1),4),((1,0),2)])
  (.node (false,[((1,2),1),((2,1),5)])
  (.node (false,[((4,1),1),((4,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),2),((2,0),2)]) .empty .empty))
  (.node (false,[((2,1),1),((2,0),2)])
  (.node (false,[((4,0),4)]) .empty .empty)
  (.node (false,[((3,1),2),((4,0),2)]) .empty .empty))))
  (.node (false,[((1,0),5)])
  (.node (false,[((1,1),2)])
  (.node (false,[((2,0),6)])
  (.node (false,[((2,1),1),((2,0),5)])
  (.node (true,[((4,0),2)]) .empty .empty)
  .empty)
  (.node (false,[((3,1),5)]) .empty .empty))
  (.node (false,[((2,1),1)])
  (.node (true,[((1,1),2)]) .empty .empty)
  (.node (true,[((3,0),2)]) .empty .empty)))
  (.node (false,[((0,1),4)])
  (.node (false,[((1,1),1),((1,0),6)])
  (.node (false,[((4,0),2)]) .empty .empty)
  (.node (true,[((2,1),4)]) .empty .empty))
  (.node (false,[((2,1),2),((2,0),2)])
  (.node (false,[((2,2),1),((2,0),3)]) .empty .empty)
  (.node (false,[((2,2),1),((3,1),3)]) .empty .empty)))))))
def nwF3_74WTree : BinTree (List ℕ) :=
  (.node [0]
  (.node [608174081,604241921]
  (.node [1346371587,738459649,1413480449,1476657155]
  (.node [2554331143,1006895105,2617507842,2684616707,2751725572,2818834437,2889875457,2953052167]
  (.node [4034920453,1816395777,4098097154,4165206019,2088763393,4232314885]
  (.node [5310251011,3762814977,5440536578,5172101633]
  (.node [7663255555,5310513153,7726432258,5176295937]
  (.node [0] .empty .empty)
  .empty)
  (.node [5247336449,3699900417,5448400897,5310513153] .empty .empty))
  (.node [4303618049,2152202241,4366532610,4433641475,4500750340,2491416577,4567859206]
  (.node [621019137,617086977] .empty .empty)
  (.node [8871215107,7994867713,8061976578,5176295937] .empty .empty)))
  (.node [5045747714,3565420545,5108924418]
  (.node [4034920453,1816395777,4098097154,4165206019,2088763393,4232314885]
  (.node [6052642817,4035444737,6115557378,6182666243,4240441345,6249775109]
  (.node [5188616193,5184684033] .empty .empty)
  .empty)
  (.node [9005170691,7927496705,5918162945,7994605571] .empty .empty))
  (.node [620756993,616824833]
  (.node [5176033281,5172101121] .empty .empty)
  (.node [5184421889,5180489729] .empty .empty))))
  (.node [612368385,608436225]
  (.node [0]
  (.node [5578686466,3897032705,5708972545,1753219073,3963879428]
  (.node [7864582146,5578948609,7927759361,3972005889,5645795332]
  (.node [5188616193,5184684033] .empty .empty)
  .empty)
  (.node [7801406977,5515771905,7864582146,5653921793,7797473284] .empty .empty))
  (.node [4567859206,2483552257,7248282113,7315390978,5771887105,5838995970,5167907329]
  (.node [7532969986,5046009857,7596146690] .empty .empty)
  (.node [621019137,617086977] .empty .empty)))
  (.node [5247074307,3699638273,3770679297,5310251011]
  (.node [4232314885,2080899073,6442975234,5771887105,5838995970,5167907329]
  (.node [0]
  (.node [624951297,621281281] .empty .empty)
  .empty)
  (.node [9005432833,7927758849,5985271809,7994867713] .empty .empty))
  (.node [7596146690,5109186561,5176295937]
  (.node [7667188737,5247336449,5318377473,7663255555] .empty .empty)
  (.node [7667187713,9274130433,9341239298,7663255555] .empty .empty)))))
  (.node [1816133637,872677377,1879310338,1946419203,2017460225,2080636933]
  (.node []
  (.node [4638900742,2554593281,4702076930,4769185795,4836294660,4903403525,2961178625,4970512902]
  (.node [3833593860,1547960321,3896770562,1753219073,3963879428]
  (.node [5515509764,3833856001,5578686466,3972005889,5645795332]
  (.node [625213441,621281281] .empty .empty)
  .empty)
  (.node [7663255555,5310513153,7726432258,5176295937] .empty .empty))
  (.node [6719537155,4433903617,6984040961,7051149826,4500750340,2491416577,4567859206]
  (.node [616824833,612892673] .empty .empty)
  (.node [0] .empty .empty)))
  (.node [3628335106,1275592705,5167907329]
  (.node [6115557378,4098359297,6312951810,4165206019,2088763393,4232314885]
  (.node [8266973186,6182928385,8397520898,7927759361,4240441345,6249775109]
  (.node [624951297,621019137] .empty .empty)
  .empty)
  (.node [9005170691,7927758849,5985271809,7994867713] .empty .empty))
  (.node [7532969986,5046009857,7596146690]
  (.node [5180227585,5176295425] .empty .empty)
  (.node [7667188737,9147777537,9206759425,7663255553] .empty .empty))))
  (.node [3699376131,1346633729,1484783617,3762552835]
  (.node [608436225,604504065]
  (.node [5645795332,3964141569,5910299137,5977408002,5172101633]
  (.node [6052380677,6048448513,8128823297,8195932161,8263041025,6249775105]
  (.node [5188616194,5184684033,5188878337] .empty .empty)
  .empty)
  (.node [7801405953,7864844289,9005695489,5653921793,7797473284] .empty .empty))
  (.node [0]
  (.node [5179965441,5176033281] .empty .empty)
  (.node [5188354050,7533232129,8539865090] .empty .empty)))
  (.node [3699638273,1346895873,1484783617,3762552835]
  (.node [6589251590,4303618049,6652428290,6719537155,6786646020,4575985665,6853754886]
  (.node [] .empty .empty)
  (.node [7994605571,5910298625,5977407490,5172101633] .empty .empty))
  (.node [5247074307,3699638273,3770679297,5310251011]
  (.node [8674083330,7663517697,8737259522,5180490241] .empty .empty)
  (.node [9210691586,5247598593,9274130433,7663517697] .empty .empty))))))
  (.node [1212153858,671350785,1275330562]
  (.node [1547698180,805568513,1610874882,1681915905,1745092612]
  (.node [3024093192,1074003969,3087269890,3154378755,3221487620,3288596485,3355705350,3426746369,3489923080]
  (.node [4303355910,2151940097,4366532610,4433641475,4500750340,2491416577,4567859206]
  (.node [5515509764,3833856001,5578686466,3972005889,5645795332]
  (.node [7801406977,5515771905,7864582146,5653921793,7797473284]
  (.node [625213441,621281281] .empty .empty)
  .empty)
  (.node [5310251011,3762814977,5440536578,5172101633] .empty .empty))
  (.node [6652428290,4366794753,6916932097,4433641475,4500750340,2491416577,4567859206]
  (.node [612630529,608698369] .empty .empty)
  (.node [0] .empty .empty)))
  (.node [3565158402,1212416001,3628335106]
  (.node [4035182593,1816657921,4098097154,4165206019,2088763393,4232314885]
  (.node [8199864323,6115819521,8330412034,6182666243,4240441345,6249775109]
  (.node [625213441,617086977] .empty .empty)
  .empty)
  (.node [9005170691,7927496705,5918162945,7994605571] .empty .empty))
  (.node [616824833,612892673]
  (.node [5180227585,5176295425] .empty .empty)
  (.node [5184421889,5180489729] .empty .empty))))
  (.node [3565158402,1212416001,3628335106]
  (.node [616562689,612630529]
  (.node [3963879428,1745354753,5771887105,5838995970,5167907329]
  (.node [7797473284,5646057473,7994868225,8061977090,5176295937]
  (.node [5188616193,5184684033] .empty .empty)
  .empty)
  (.node [7801406465,5516034049,7864582146,5653921793,7797473284] .empty .empty))
  (.node [6853754886,4568121345,7386694145,7453803010,5910299137,5977408002,5172101633]
  (.node [8539865090,7596408833,5180490241] .empty .empty)
  (.node [5188616194,8540127233,5184684545] .empty .empty)))
  (.node [3699376131,1346633729,1484783617,3762552835]
  (.node [6249775109,4232577025,6514278402,5910299137,5977408002,5172101633]
  (.node [0]
  (.node [621019137,617086977] .empty .empty)
  .empty)
  (.node [7994605571,5910298625,5977407490,5172101633] .empty .empty))
  (.node [7667188737,5247336449,5318377473,7663255555]
  (.node [7667188225,5247598593,5318377473,7663255555] .empty .empty)
  (.node [9210692098,5247598593,9274130433,7663517697] .empty .empty)))))
  (.node [2151677958,939786241,2214854658,2281963523,2349072388,2420113409,2483290118]
  (.node [0]
  (.node [0]
  (.node [3833856001,1548222465,3896770562,1753219073,3963879428]
  (.node [5515771905,3834118145,5578686466,3972005889,5645795332]
  (.node [625213441,621281281] .empty .empty)
  .empty)
  (.node [5188354050,8812233218,8879341570,7805599745,8942518787] .empty .empty))
  (.node [6786646020,4501012481,7118258689,7185367554,5708972545,2491416577,4567859206]
  (.node [5188354050,7533232129,8539865090] .empty .empty)
  (.node [625213441,621281281] .empty .empty)))
  (.node [5108924418,3628597249,5172101633]
  (.node [6182666243,4165468161,6380060674,5708972545,2088763393,4232314885]
  (.node [6249775109,6245842945,8460435457,7994868225,8061977090,5176295937]
  (.node [624951297,621019137] .empty .empty)
  .empty)
  (.node [9005432833,7927758849,5918162945,7994605571] .empty .empty))
  (.node [5045747714,3565420545,5108924418]
  (.node [5188354050,8610906625,7671382017,8674083330] .empty .empty)
  (.node [9210691586,5247598593,9206759426,7663255554] .empty .empty))))
  (.node [3833593860,1547960321,3896770562,1753219073,3963879428]
  (.node [612630529,608698369]
  (.node [6052380677,4035182593,6115557378,6182666243,4240441345,6249775109]
  (.node [6052380677,4035182593,6115557378,6182666243,4240441345,6249775109]
  (.node [5188354049,5184421889] .empty .empty)
  .empty)
  (.node [8942518787,7797735425,8871477761,9072804354,5180490241] .empty .empty))
  (.node [0]
  (.node [5176033281,5172101121] .empty .empty)
  (.node [5184159745,5180227585] .empty .empty)))
  (.node [3762552835,1476919297,5369233410,5167907329]
  (.node [4303355910,2151940097,4366532610,4433641475,4500750340,2491416577,4567859206]
  (.node [624951297,621019137] .empty .empty)
  (.node [8871215107,7994867713,8061976578,5176295937] .empty .empty))
  (.node [5247336449,3699900417,3770679297,5310251011]
  (.node [5247074307,3699900417,5448400897,5310513153] .empty .empty)
  (.node [7663255555,7659323393,9404153857,5180490241] .empty .empty)))))))
set_option maxHeartbeats 16000000 in
theorem nwF3_74_valid : checkNonWTreeFin3 7 4 nwF3_74Table nwF3_74Table nwF3_74WTree = true :=
  by rfl

private theorem cap1_7_4_00 : cap1 7 4 0 0 = 167 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(7, 4)`, `n = 1..20` (`DDDDDDDDDNPNNNNNNNNN`). -/
theorem fin3_misere_7_4_le_20 :
    Misere3Draw 7 4 ([] : List (Fin 1)) ∧
    Misere3Draw 7 4 ([] : List (Fin 2)) ∧
    Misere3Draw 7 4 ([] : List (Fin 3)) ∧
    Misere3Draw 7 4 ([] : List (Fin 4)) ∧
    Misere3Draw 7 4 ([] : List (Fin 5)) ∧
    Misere3Draw 7 4 ([] : List (Fin 6)) ∧
    Misere3Draw 7 4 ([] : List (Fin 7)) ∧
    Misere3Draw 7 4 ([] : List (Fin 8)) ∧
    Misere3Draw 7 4 ([] : List (Fin 9)) ∧
    Misere3Win 7 4 ([] : List (Fin 10)) ∧
    Misere3Loss 7 4 ([] : List (Fin 11)) ∧
    Misere3Win 7 4 ([] : List (Fin 12)) ∧
    Misere3Win 7 4 ([] : List (Fin 13)) ∧
    Misere3Win 7 4 ([] : List (Fin 14)) ∧
    Misere3Win 7 4 ([] : List (Fin 15)) ∧
    Misere3Win 7 4 ([] : List (Fin 16)) ∧
    Misere3Win 7 4 ([] : List (Fin 17)) ∧
    Misere3Win 7 4 ([] : List (Fin 18)) ∧
    Misere3Win 7 4 ([] : List (Fin 19)) ∧
    Misere3Win 7 4 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_74_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 1) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 603979777) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_74_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 2) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 671088642) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_74_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 3) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 738197507) (by rfl),
   nonWFin3_draw (α := Fin 4) (by omega) (by omega) nwF3_74_valid List.nodup_nil (idx := 3) rfl (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 4) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 805306372) (by rfl),
   nonWFin3_draw (α := Fin 5) (by omega) (by omega) nwF3_74_valid List.nodup_nil (idx := 4) rfl (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 5) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h) (w := 872415237) (by rfl),
   nonWFin3_draw (α := Fin 6) (by omega) (by omega) nwF3_74_valid List.nodup_nil (idx := 5) rfl (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 6) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 939524102) (by rfl),
   nonWFin3_draw (α := Fin 7) (by omega) (by omega) nwF3_74_valid List.nodup_nil (idx := 6) rfl (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 7) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h) (w := 1006632967) (by rfl),
   nonWFin3_draw (α := Fin 8) (by omega) (by omega) nwF3_74_valid List.nodup_nil (idx := 7) rfl (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 8) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h) (w := 1073741832) (by rfl),
   nonWFin3_draw (α := Fin 9) (by omega) (by omega) nwF3_74_valid List.nodup_nil (idx := 8) rfl (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 9) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h) (w := 1140850697) (by rfl),
   pOnlyFin3_win (α := Fin 10) (by omega) (by omega) pF3_74_valid List.nodup_nil (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 10) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 67113472) (by rfl),
   pOnlyFin3_loss (α := Fin 11) (by omega) (by omega) pF3_74_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 11) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h),
   pOnlyFin3_win (α := Fin 12) (by omega) (by omega) pF3_74_valid List.nodup_nil (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 12) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 12)) (false, [((0, 0), 12)]) at h; exact h) (w := 134217739) (by rfl),
   pOnlyFin3_win (α := Fin 13) (by omega) (by omega) pF3_74_valid List.nodup_nil (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 13) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 13)) (false, [((0, 0), 13)]) at h; exact h) (w := 201332225) (by rfl),
   pOnlyFin3_win (α := Fin 14) (by omega) (by omega) pF3_74_valid List.nodup_nil (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 14) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 14)) (false, [((0, 0), 14)]) at h; exact h) (w := 268435469) (by rfl),
   pOnlyFin3_win (α := Fin 15) (by omega) (by omega) pF3_74_valid List.nodup_nil (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 15) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 15)) (false, [((0, 0), 15)]) at h; exact h) (w := 335544334) (by rfl),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_74_valid List.nodup_nil (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 16) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 16)) (false, [((0, 0), 16)]) at h; exact h) (w := 402660353) (by rfl),
   pOnlyFin3_win (α := Fin 17) (by omega) (by omega) pF3_74_valid List.nodup_nil (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 17) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 17)) (false, [((0, 0), 17)]) at h; exact h) (w := 469769729) (by rfl),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_74_valid List.nodup_nil (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 18) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 18)) (false, [((0, 0), 18)]) at h; exact h) (w := 536879105) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_74_valid List.nodup_nil (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 19) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 19)) (false, [((0, 0), 19)]) at h; exact h) (w := 603980816) (by rfl),
   pOnlyFin3_win (α := Fin 20) (by omega) (by omega) pF3_74_valid List.nodup_nil (by have h := matches3_nil_fin (a := 7) (d := 4) (n := 20) (by omega) (by omega) (by omega); rw [cap1_7_4_00] at h; change Matches3 7 4 ([] : List (Fin 20)) (false, [((0, 0), 20)]) at h; exact h) (w := 671091725) (by rfl)⟩

end RunGameZ
