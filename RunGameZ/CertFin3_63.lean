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

def pF3_63Table : BinTree Fin3State :=
  (.node (false,[((1,0),7)])
  (.node (false,[((1,0),8)])
  (.node (false,[((0,1),5),((1,0),5)])
  (.node (false,[((0,1),4),((1,0),10)])
  (.node (true,[((2,0),2)])
  (.node (true,[((1,1),5),((2,0),6)])
  (.node (true,[((2,1),7),((3,0),3)]) .empty .empty)
  .empty)
  (.node (true,[((3,1),1),((4,0),3)])
  (.node (true,[((3,1),2),((4,0),5)]) .empty .empty)
  .empty))
  (.node (false,[((1,1),2),((3,0),5)])
  (.node (true,[((3,1),1),((3,0),1)])
  (.node (true,[((2,1),5),((3,0),5)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),2),((3,0),7)])
  (.node (true,[((3,1),5),((4,0),3)]) .empty .empty)
  .empty)))
  (.node (false,[((2,1),2),((3,0),3)])
  (.node (false,[((1,1),1),((2,1),1),((3,0),4)])
  (.node (false,[((3,1),1),((4,0),2)])
  (.node (false,[((2,1),2),((3,0),10)]) .empty .empty)
  .empty)
  (.node (false,[((2,1),7),((3,0),3)])
  (.node (true,[((3,1),1),((4,0),4)]) .empty .empty)
  .empty))
  (.node (true,[((1,1),3),((2,0),7)])
  (.node (false,[((2,1),1),((4,0),3)])
  (.node (true,[((3,1),3),((4,0),2)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),5),((3,0),3)]) .empty .empty))))
  (.node (false,[((0,1),7),((1,0),5)])
  (.node (false,[((0,1),4),((1,0),12)])
  (.node (true,[])
  (.node (true,[((1,1),3),((2,0),10)])
  (.node (true,[((2,1),2),((3,0),8)]) .empty .empty)
  .empty)
  (.node (false,[((2,1),1),((4,0),4)])
  (.node (true,[((3,1),4),((4,0),3)]) .empty .empty)
  .empty))
  (.node (false,[((1,1),3),((2,0),9)])
  (.node (true,[((3,1),1),((4,0),2)])
  (.node (false,[((3,1),5),((4,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),4),((3,0),4)])
  (.node (false,[((3,1),5),((4,0),4)]) .empty .empty)
  .empty)))
  (.node (true,[((2,0),4)])
  (.node (false,[((2,1),2),((3,0),5)])
  (.node (false,[((2,1),1),((4,0),2)])
  (.node (true,[((2,1),3),((3,0),7)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),3),((3,0),5)])
  (.node (true,[((3,1),3),((4,0),5)]) .empty .empty)
  .empty))
  (.node (false,[((1,1),3),((2,0),10)])
  (.node (false,[((3,1),1),((4,0),4)])
  (.node (false,[((3,1),1),((4,0),5)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),2),((3,0),6)]) .empty .empty)))))
  (.node (false,[((1,0),9)])
  (.node (false,[((0,1),6),((1,0),5)])
  (.node (false,[((0,1),4),((1,0),11)])
  (.node (true,[((2,1),1),((2,0),1)])
  (.node (false,[((1,1),3),((2,0),11)])
  (.node (false,[((2,1),2),((3,0),9)]) .empty .empty)
  .empty)
  (.node (true,[((3,1),3),((4,0),1)])
  (.node (true,[((3,1),3),((4,0),4)]) .empty .empty)
  .empty))
  (.node (true,[((1,1),1),((2,0),3)])
  (.node (false,[((3,1),1),((4,0),3)])
  (.node (true,[((2,1),6),((3,0),4)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),3),((3,0),6)])
  (.node (true,[((3,1),4),((4,0),5)]) .empty .empty)
  .empty)))
  (.node (false,[((1,1),1),((2,1),1),((3,0),3)])
  (.node (true,[((2,0),5)])
  (.node (true,[((3,1),1),((4,0),1)])
  (.node (true,[((2,1),2),((3,0),9)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),4),((3,0),5)])
  (.node (true,[((3,1),3),((4,0),3)]) .empty .empty)
  .empty))
  (.node (true,[((1,1),3),((2,0),6)])
  (.node (true,[((2,1),1),((4,0),2)])
  (.node (true,[((3,1),2),((4,0),4)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),2),((3,0),4)]) .empty .empty))))
  (.node (false,[((0,1),8),((1,0),5)])
  (.node (false,[((0,1),11),((1,0),5)])
  (.node (false,[((2,1),2),((3,0),4)])
  (.node (true,[((1,1),4),((2,0),7)])
  (.node (true,[((2,1),5),((3,0),4)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),1),((3,0),1)])
  (.node (true,[((3,1),5),((4,0),2)]) .empty .empty)
  .empty))
  (.node (true,[((1,1),3),((2,0),8)])
  (.node (true,[((3,1),2),((4,0),1)])
  (.node (true,[((3,1),5),((4,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),2),((3,0),5)]) .empty .empty)))
  (.node (true,[((2,1),1),((2,0),3)])
  (.node (false,[((1,1),1),((2,1),1),((3,0),5)])
  (.node (true,[((3,0),2)])
  (.node (true,[((2,1),4),((3,0),6)]) .empty .empty)
  .empty)
  (.node (false,[((2,1),2),((3,0),8)])
  (.node (true,[((3,1),4),((4,0),4)]) .empty .empty)
  .empty))
  (.node (true,[((1,1),3),((2,0),9)])
  (.node (true,[((3,1),2),((4,0),2)])
  (.node (true,[((3,1),1),((4,0),5)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),2),((3,0),3)]) .empty .empty))))))
def pF3_63WTree : BinTree (List ℕ) :=
  (.node [746587139,813695491,876872192,943981057,1011089920,1078198785,1145307648]
  (.node [1216349188,1283457540,1346634240,876872192,943981057,1011089920,1078198785,1145307648]
  (.node [1346634240,1346634240,1346634240,1346633728,876609540,872677888,1610875392,1011089920,1078198785,1145307648]
  (.node [1681915913,1749025288,1816134663,1883244038,1677983747,1745093122,1812201985,1879310848,1346634240,876872192,943981057,1011089920,1078198785,1145307648]
  (.node [1153433600,1149501440]
  (.node [3498049541,3565158405,3900702725,4034920964,4169139203,3494117380,4433641476,3963879939,2558788096,2625896961,1149501952]
  (.node [5515509762,4978639361,5045747714,3099590658,2764046338,2428502529,5511577605,4974706693,1153696256] .empty .empty)
  .empty)
  (.node [1157627905,1153695744,1157890048,1157890049]
  (.node [1157890048,1157627905,1153696256,1157890048,1157890049,1157890049] .empty .empty)
  .empty))
  (.node [3300917252,3166700035,3292790785,3158573568,3091464704,3225682432,1153696256]
  (.node [1157627904,1153695744]
  (.node [5783945220,5381292036,5112856580,5582618628,3166700035,5780013060,5847121924,5511577604,4974706692,1153696256] .empty .empty)
  .empty)
  (.node [5247074309,5247074821,5243142145,5310251009,5377359873,5444468737,5511577601,4974706689,1153696256]
  (.node [1157890049,1157890049,1157890048,1157627905,1153696256,1157890048,1157890049] .empty .empty)
  .empty)))
  (.node [2361393154,2428502529,2357460993,2424570368,1153696256]
  (.node [2898264067,2764046850,2890137600,2760114176,2827223040,1153696256]
  (.node [1157627905,1153695744,1157890048]
  (.node [5179965445,5247074821,5176033281,5243142656,5310251520,5712904704,5914231296,5981339649,5847122432,5511578112,4907597825,1153696256] .empty .empty)
  .empty)
  (.node [4911530497,4978639361,4978639361,5045747714,3099590658,2764046338,2428502529,5041816067,4907597829,1153696256]
  (.node [1157627905,1153695744,1157890048,1157890049,1157890049] .empty .empty)
  .empty))
  (.node [3565158917,3900703237,4034921476,4098097154,3561226242,3829661698,3963879426,2558788096,2625896961,1149501952]
  (.node [1157627905,1149501440,1157890048,1157890049]
  (.node [1157890049,1157890048,1157627905,1153696256,1157890048] .empty .empty)
  .empty)
  (.node [4978639361,5045747714,3099590658,2764046338,2428502529,5041816067,4974706692,1153696256] .empty .empty))))
  (.node [1346634240,1346634240,1346634240,1346634240,1346634240,1346633728,876609540,872677888,1610875392,1011089920,1078198785,1145307648]
  (.node [2151677963,2218787338,2017461257,1749026312,2147745795,2214855170,2013528577,1745093120,2281964032,2080637440,1346634240,876872192,943981057,1011089920,1078198785,1145307648]
  (.node []
  (.node [4571791369,4370465288,3699377159,4567859202,4366533121,4634968577,4702077441,4769186305,4836295169,4232314882,2558788096,2625896961,1149501952]
  (.node [5247074309,5247074821,5243142145,5310251009,5712904193,5780013057,5847121921,5511577601,4974706689,1153696256] .empty .empty)
  .empty)
  (.node [1157627905,1149501440,1157890048,1157890049,1157890049]
  (.node [1157890049,1157890049,1157890048,1157627905,1153696256,1157890048,1157890049] .empty .empty)
  .empty))
  (.node [3430943235,3498051077,3565159941,3628335106,3695444481,3762553345,3494117889,3829662208,3427008514,2558788096,2625896961,1149501952]
  (.node [1157627905,1153695744,1157890048]
  (.node [1157890049,1157890049,1157890049,1157890048,1157627904,1153696256] .empty .empty)
  .empty)
  (.node [4978639873,5045748226,3166699523,2764046850,3162767873,5041816066,4974706691,1153696256]
  (.node [1157890049,1157890049,1157890049,1157890048,1157627905,1153696256,1157890048,1157890049,1157890049] .empty .empty)
  .empty)))
  (.node [2428502529,2558787584,2625896449,1149501952]
  (.node [3032481796,3099591682,3028549633,3162767872,3095659008,3229876736,1153696256]
  (.node [1157627905,1149501440,1157890048]
  (.node [5314183173,5247074309,5247074821,5310251010,5712904194,5780013058,5847121922,5511577602,4974706690,1153696256] .empty .empty)
  .empty)
  (.node [5112856580,5045748738,3166700035,5108924418,3162767872,5041816065,4974706690,1153696256]
  (.node [1157890049,1157890048,1157627905,1153696256,1157890048,1157890049,1157890049] .empty .empty)
  .empty))
  (.node [3430943747,4236250115,3699377159,4299423746,4366533121,3695444480,3762553344,3494117888,4433641984,3427008514,2558788096,2625896961,1149501952]
  (.node [1157627905,1153695744,1157890048,1157890049,1157890049]
  (.node [1157627905,1153695744,1157890048,1157890049,1157890049,1157890049] .empty .empty)
  .empty)
  (.node [5247074309,5582619140,5243142145,5108924417,5645795329,5041816064,4974706689,1153696256] .empty .empty)))))
  (.node [1417675781,1484784133,1551892485,1346634240,876872192,943981057,1011089920,1078198785,1145307648]
  (.node [1346634240,1346634240,1346634240,1346634240,1346633728,876609540,872677888,1610875392,1011089920,1078198785,1145307648]
  (.node [1950351370,2017460745,1749025800,1816135175,1946419203,2013528578,1745093121,1812201984,2080637441,1346634240,876872192,943981057,1011089920,1078198785,1145307648]
  (.node [1153433600,1149501440]
  (.node [3430944259,4236250627,4370465800,4500750338,4567859713,4366533120,4634968576,4702077440,4769186304,4836295168,3427008514,2558788096,2625896961,1149501952]
  (.node [5179965445,5247074821,5176033281,5243142656,5310251520,5712904704,5780013568,5847122432,5511578112,4907597825,1153696256] .empty .empty)
  .empty)
  (.node [1157890049,1157890048,1157627904,1153696256]
  (.node [1157890049,1157890048,1157627905,1153696256,1157890048,1157890049,1157890049] .empty .empty)
  .empty))
  (.node [2558525442,2554593280,3359899648,1149501952]
  (.node [1157627905,1153695744,1157890048,1157890049]
  (.node [5851054083,5448400899,5649727491,5045748226,3166699523,2764046850,5847121925,5511577605,4974706693,1153696256] .empty .empty)
  .empty)
  (.node [5314183173,5247074309,5045749250,5310251010,5377359874,5444468738,5511577602,4974706690,1153696256]
  (.node [1157890049,1157890049,1157890048,1157627905,1153696256,1157890048,1157890049,1157890049] .empty .empty)
  .empty)))
  (.node [2495610882,2428502529,2487484416,2424569856,1153696256]
  (.node [2764046850,2965372930,2558788096,2625896961,1149501952]
  (.node [1157627904,1153695744]
  (.node [5247074309,5247074821,5243142145,5310251009,5712904193,5914230785,5780013568,5847121921,5511577601,4974706689,1153696256] .empty .empty)
  .empty)
  (.node [4978640385,4978640385,5045748738,3166700035,5108924930,3162767872,5041816065,4974706691,1153696256]
  (.node [1157890049,1157890048,1157627905,1153696256,1157890048,1157890049] .empty .empty)
  .empty))
  (.node [3900702725,4034920964,4169139203,3896770562,4030988801,4165206528,2558788096,2625896961,1149501952]
  (.node [1157627905,1149501440,1157890048]
  (.node [1157890048,1157627905,1153696256,1157890048,1157890049,1157890049] .empty .empty)
  .empty)
  (.node [3166699523,2764046850,3162767361,3095658497,3229876225,1153696256] .empty .empty))))
  (.node [1346634240,1346634240,1346634240,1346634240,1346634240,1346634240,1346633728,876609540,872677888,1610875392,1011089920,1078198785,1145307648]
  (.node [1346634240,1346634240,1346634240,1346634240,1346634240,1346634240,1346634240,1346634240,1346634240,1346633728,876609540,872677888,1610875392,1011089920,1078198785,1145307648]
  (.node [2696937475,2764046850,2693005313,2760114688,2827223552,1153696256]
  (.node [3766484998,4102029318,3900703237,4034921476,3762552835,3494117379,4433641475,3963879938,2558788096,2625896961,1149501952]
  (.node [5448400899,5649727491,5045748226,3166699523,2764046850,5444468740,5511577604,4974706692,1153696256] .empty .empty)
  .empty)
  (.node [1153433600,1149501440]
  (.node [1157890049,1157890049,1157890048,1157627905,1153696256,1157890048] .empty .empty)
  .empty))
  (.node [3699376135,3565159429,3900703749,3695443970,3762552834,3494117378,3829662209,3963879937,2558788096,2625896961,1149501952]
  (.node [1157890048,1157627904,1153696256]
  (.node [1157890049,1157890049,1157890048,1157627904,1153696256] .empty .empty)
  .empty)
  (.node [5045748738,3166700035,5578686465,3162767872,5041815553,3229876736,1153696256] .empty .empty)))
  (.node [2428502529,2558787584,2625896449,1149501952]
  (.node [3300917252,3166700035,3292790784,3162767360,3095658496,3229876224,1153696256]
  (.node [1157627904,1153695744]
  (.node [5716836357,5314183173,5247074309,5582619140,5712904195,5780013059,5847121923,5511577603,4974706691,1153696256] .empty .empty)
  .empty)
  (.node [4911532545,4978641409,5176033281,5243142656,5310251520,5377360384,5444469248,5511578112,4907597825,1153696256]
  (.node [1157890049,1157890049,1157890048,1157627905,1153696256,1157890048,1157890049,1157890049] .empty .empty)
  .empty))
  (.node [4370464776,3699376647,4102030342,4366532610,3695444481,3762553345,3494117889,4433641985,4232314882,2558788096,2625896961,1149501952]
  (.node [1157890048,1157627905,1153696256,1157890048]
  (.node [1157627905,1153695744,1157890048,1157890049,1157890049] .empty .empty)
  .empty)
  (.node [2764046338,2428502529,2760114177,2827223041,1153696256] .empty .empty))))))
set_option maxHeartbeats 16000000 in
theorem pF3_63_valid : checkPTreeFin3 6 3 pF3_63Table pF3_63Table pF3_63WTree = true :=
  by rfl

def nwF3_63Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  (.node (false,[((0,0),2)])
  (.node (false,[((0,0),4)])
  (.node (false,[])
  (.node (true,[])
  (.node (true,[((2,1),1),((2,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((2,0),5)])
  (.node (false,[((2,1),1),((3,0),1)]) .empty .empty)
  .empty))
  (.node (false,[((1,0),4)])
  (.node (true,[((1,0),2)])
  (.node (false,[((3,1),1),((3,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((3,0),2)]) .empty .empty)))
  (.node (false,[((0,0),6)])
  (.node (false,[((1,0),2)])
  (.node (false,[((1,1),1),((1,0),1)])
  (.node (false,[((4,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((1,1),1),((1,0),3)]) .empty .empty))
  (.node (false,[((0,1),1),((1,0),5)])
  (.node (false,[((2,0),4)])
  (.node (true,[((3,0),2)]) .empty .empty)
  .empty)
  (.node (false,[((3,0),3)]) .empty .empty))))
  (.node (false,[((0,0),3)])
  (.node (false,[((0,0),5)])
  (.node (false,[((1,0),1)])
  (.node (false,[((2,0),2)])
  (.node (false,[((1,1),1),((2,0),3)]) .empty .empty)
  .empty)
  (.node (true,[((1,0),4)]) .empty .empty))
  (.node (false,[((1,0),5)])
  (.node (true,[((1,1),1),((1,0),1)])
  (.node (false,[((3,1),1),((4,0),2)]) .empty .empty)
  .empty)
  (.node (false,[((2,1),1),((2,0),1)]) .empty .empty)))
  (.node (false,[((0,0),7)])
  (.node (false,[((1,0),3)])
  (.node (false,[((2,0),3)])
  (.node (false,[((3,1),1),((4,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((3,0),1)]) .empty .empty))
  (.node (false,[((2,0),1)])
  (.node (false,[((1,1),1),((1,0),3)])
  (.node (true,[((3,1),1),((3,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,0),2)]) .empty .empty)))))
def nwF3_63WTree : BinTree (List ℕ) :=
  (.node [0]
  (.node [473956353,470024193]
  (.node [1077936131,604241921,1141112834,1006895617]
  (.node []
  (.node []
  (.node [1019215873,1015283713] .empty .empty)
  .empty)
  (.node [2428502531,1954807809,2491679233,2558788098,1015284225]
  (.node [482344961,478412801] .empty .empty)
  .empty))
  (.node [1820327939,1078198273,1883504642,1011089921]
  (.node [1015021569,1011089409]
  (.node [486539265,482607105] .empty .empty)
  .empty)
  (.node [486539265,482607105] .empty .empty)))
  (.node [1413480453,738459649,1476657154,1275331073,1342439938,1006895617]
  (.node [478150657,474218497]
  (.node [478150657,474218497]
  (.node [0] .empty .empty)
  .empty)
  (.node [2491416579,2017722369,2084831234,1011089921] .empty .empty))
  (.node [1413480453,1409548289,2147745793,2017722881,2084831746,1011089921]
  (.node [2294284802,1820590081,2357460994,1015284225]
  (.node [1023410177,1019478017] .empty .empty)
  .empty)
  (.node [1023410178,2227437569,1019478529] .empty .empty))))
  (.node [943718402,537133057,1006895617]
  (.node [1212153860,671350785,1275331073,1342439938,1006895617]
  (.node [0]
  (.node [482344961,478412801]
  (.node [1820327939,1816395777,2621702145,1015284225] .empty .empty)
  .empty)
  (.node [2491416579,2017722369,2084831234,1011089921] .empty .empty))
  (.node [1954545668,1212416001,2017722881,2084831746,1011089921]
  (.node [1015021569,1011089409]
  (.node [1023410178,1019478017,1023672321] .empty .empty)
  .empty)
  (.node [482344961,478412801] .empty .empty)))
  (.node [1547698182,805568513,1610875393,1677984258,1275331073,1342439938,1006895617]
  (.node [1753219074,943980545,1011089921]
  (.node [2227175426,1753481217,1015284225]
  (.node [486539265,482607105] .empty .empty)
  .empty)
  (.node [0] .empty .empty))
  (.node [0]
  (.node [1820327939,1078198273,1883504642,1011089921]
  (.node [1023410177,1019478017] .empty .empty)
  .empty)
  (.node [1019215873,1015283713] .empty .empty)))))
set_option maxHeartbeats 16000000 in
theorem nwF3_63_valid : checkNonWTreeFin3 6 3 nwF3_63Table nwF3_63Table nwF3_63WTree = true :=
  by rfl

private theorem cap1_6_3_00 : cap1 6 3 0 0 = 41 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(6, 3)`, `n = 1..20` (`DDDDDDDNNNNNNNNNNNNN`). -/
theorem fin3_misere_6_3_le_20 :
    Misere3Draw 6 3 ([] : List (Fin 1)) ∧
    Misere3Draw 6 3 ([] : List (Fin 2)) ∧
    Misere3Draw 6 3 ([] : List (Fin 3)) ∧
    Misere3Draw 6 3 ([] : List (Fin 4)) ∧
    Misere3Draw 6 3 ([] : List (Fin 5)) ∧
    Misere3Draw 6 3 ([] : List (Fin 6)) ∧
    Misere3Draw 6 3 ([] : List (Fin 7)) ∧
    Misere3Win 6 3 ([] : List (Fin 8)) ∧
    Misere3Win 6 3 ([] : List (Fin 9)) ∧
    Misere3Win 6 3 ([] : List (Fin 10)) ∧
    Misere3Win 6 3 ([] : List (Fin 11)) ∧
    Misere3Win 6 3 ([] : List (Fin 12)) ∧
    Misere3Win 6 3 ([] : List (Fin 13)) ∧
    Misere3Win 6 3 ([] : List (Fin 14)) ∧
    Misere3Win 6 3 ([] : List (Fin 15)) ∧
    Misere3Win 6 3 ([] : List (Fin 16)) ∧
    Misere3Win 6 3 ([] : List (Fin 17)) ∧
    Misere3Win 6 3 ([] : List (Fin 18)) ∧
    Misere3Win 6 3 ([] : List (Fin 19)) ∧
    Misere3Win 6 3 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_63_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 1) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 469762049) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_63_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 2) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 536870914) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_63_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 3) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 603979779) (by rfl),
   nonWFin3_draw (α := Fin 4) (by omega) (by omega) nwF3_63_valid List.nodup_nil (idx := 3) rfl (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 4) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 671088644) (by rfl),
   nonWFin3_draw (α := Fin 5) (by omega) (by omega) nwF3_63_valid List.nodup_nil (idx := 4) rfl (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 5) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h) (w := 738197509) (by rfl),
   nonWFin3_draw (α := Fin 6) (by omega) (by omega) nwF3_63_valid List.nodup_nil (idx := 5) rfl (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 6) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 805306374) (by rfl),
   nonWFin3_draw (α := Fin 7) (by omega) (by omega) nwF3_63_valid List.nodup_nil (idx := 6) rfl (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 7) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h) (w := 872415750) (by rfl),
   pOnlyFin3_win (α := Fin 8) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 8) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h) (w := 7) (by rfl),
   pOnlyFin3_win (α := Fin 9) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 9) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h) (w := 67108872) (by rfl),
   pOnlyFin3_win (α := Fin 10) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 10) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 134217737) (by rfl),
   pOnlyFin3_win (α := Fin 11) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 11) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h) (w := 201329157) (by rfl),
   pOnlyFin3_win (α := Fin 12) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 12) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 12)) (false, [((0, 0), 12)]) at h; exact h) (w := 268438533) (by rfl),
   pOnlyFin3_win (α := Fin 13) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 13) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 13)) (false, [((0, 0), 13)]) at h; exact h) (w := 335547909) (by rfl),
   pOnlyFin3_win (α := Fin 14) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 14) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 14)) (false, [((0, 0), 14)]) at h; exact h) (w := 402657285) (by rfl),
   pOnlyFin3_win (α := Fin 15) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 15) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 15)) (false, [((0, 0), 15)]) at h; exact h) (w := 469764106) (by rfl),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 16) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 16)) (false, [((0, 0), 16)]) at h; exact h) (w := 536872971) (by rfl),
   pOnlyFin3_win (α := Fin 17) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 17) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 17)) (false, [((0, 0), 17)]) at h; exact h) (w := 603981836) (by rfl),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 18) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 18)) (false, [((0, 0), 18)]) at h; exact h) (w := 671094277) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 19) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 19)) (false, [((0, 0), 19)]) at h; exact h) (w := 671094277) (by rfl),
   pOnlyFin3_win (α := Fin 20) (by omega) (by omega) pF3_63_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 3) (n := 20) (by omega) (by omega) (by omega); rw [cap1_6_3_00] at h; change Matches3 6 3 ([] : List (Fin 20)) (false, [((0, 0), 20)]) at h; exact h) (w := 671094277) (by rfl)⟩

end RunGameZ
