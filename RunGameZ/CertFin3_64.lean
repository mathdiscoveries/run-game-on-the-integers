/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.FiniteTable3Val
public import RunGameZ.CertFin3_64PTable
public import RunGameZ.CertFin3_64PShard0
public import RunGameZ.CertFin3_64PShard1
public import RunGameZ.CertFin3_64PShard2
public import RunGameZ.CertFin3_64PShard3
public import RunGameZ.CertFin3_64PShard4
public import RunGameZ.CertFin3_64PShard5
public import RunGameZ.CertFin3_64PShard6
public import RunGameZ.CertFin3_64PShard7

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_64WTree : BinTree (List ℕ) :=
  (.node [742396416,809504257,876612609,943720961,1010829313,1077937665,1145046017,1212154369,1279262721,1342439943,738459657]
  (.node [1413482503,268697600,1480592898,1547699206,1614807558,1681915910,1745092613,1812203522,1883242499,1950351362,2013530117,2080637449,2147748869]
  (.node [3158310912,3225419776,3288859136,3355968001,3423076864,3490185729,3557294592,3624403457,3154378759]
  pF3_64WS0
  pF3_64WS1)
  (.node [2218788360,4366275585,4437574664,4504687104,4571794945,2214854657,4630773761,4697882625,4773118467,4840226819,4907335682,4970513925,4362338816,5037621769]
  pF3_64WS2
  pF3_64WS3))
  (.node [2218788872,2285900801,2353008642,2420116994,2487226368,2554334720,2621443072,2684616710,2751727108,2818835973,2885944838,2953053703,3020161546,3087273477]
  (.node [3699378181,3766485000,3833594885,3900705792,3967814144,4030990336,4098099201,4169139200,4232316420,746586112,4299425286]
  pF3_64WS4
  pF3_64WS5)
  (.node [5104469001,5171581953,5238685707,5234754560,5309992961,5100535810,5377100290,5436080130,5503188994,5578424835,5645533187,5712642050,5775820293,5167645185,5842927626]
  pF3_64WS6
  pF3_64WS7)))
set_option maxHeartbeats 16000000 in
theorem pF3_64_valid : checkPTreeFin3 6 4 pF3_64Table pF3_64Table pF3_64WTree = true :=
  (checkPTreeFin3_node8 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) pF3_64Shard0_valid pF3_64Shard1_valid pF3_64Shard2_valid pF3_64Shard3_valid pF3_64Shard4_valid pF3_64Shard5_valid pF3_64Shard6_valid pF3_64Shard7_valid)

def nwF3_64Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  (.node (false,[((0,0),2)])
  (.node (false,[((0,0),4)])
  (.node (false,[((0,0),8)])
  (.node (false,[((1,0),6)])
  (.node (false,[((0,1),2),((2,0),3)])
  (.node (false,[((1,1),3),((2,0),3)])
  (.node (false,[((1,2),1),((3,1),1),((4,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),1),((2,0),1)]) .empty .empty))
  (.node (false,[((1,1),5),((1,0),2)])
  (.node (false,[((1,2),2),((2,1),1)])
  (.node (false,[((1,1),1),((3,1),1),((4,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,2),1),((2,0),3)]) .empty .empty)))
  (.node (false,[((1,1),1),((1,0),2)])
  (.node (false,[((1,1),4),((1,0),2)])
  (.node (false,[((1,2),1),((2,1),1)])
  (.node (false,[((1,1),1),((3,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),1),((2,1),4)]) .empty .empty))
  (.node (false,[((2,1),1),((2,0),3)])
  (.node (false,[((0,2),1),((1,1),1),((3,0),2)])
  (.node (false,[((4,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((3,1),1),((4,0),1)]) .empty .empty))))
  (.node (false,[((0,1),2)])
  (.node (false,[((2,0),2)])
  (.node (false,[((1,1),1),((2,0),5)])
  (.node (true,[])
  (.node (false,[((1,2),1),((4,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),1),((3,0),4)]) .empty .empty))
  (.node (false,[((2,1),3)])
  (.node (false,[((1,2),1),((3,0),3)])
  (.node (false,[((2,1),2),((3,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((4,1),1)]) .empty .empty)))
  (.node (false,[((0,1),2),((2,0),2)])
  (.node (false,[((0,1),2),((2,0),5)])
  (.node (true,[((2,2),1),((2,1),1)])
  (.node (false,[((3,1),2),((4,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),2),((2,1),2),((3,0),1)]) .empty .empty))
  (.node (false,[((1,1),2),((3,0),3)])
  (.node (false,[((2,2),1),((2,0),3)]) .empty .empty)
  (.node (true,[((3,2),1),((3,1),1)]) .empty .empty)))))
  (.node (false,[((0,0),6)])
  (.node (false,[])
  (.node (false,[((0,1),2),((1,0),6)])
  (.node (false,[((1,1),3),((1,0),2)])
  (.node (false,[((3,1),1)])
  (.node (true,[((3,0),2)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),4)]) .empty .empty))
  (.node (false,[((2,1),1)])
  (.node (true,[((2,2),1),((2,0),1)])
  (.node (false,[((2,1),1),((3,0),2)]) .empty .empty)
  .empty)
  (.node (true,[((2,1),3),((2,0),1)]) .empty .empty)))
  (.node (false,[((1,1),3)])
  (.node (false,[((0,2),1),((1,1),5)])
  (.node (false,[((3,1),3)])
  (.node (true,[((3,2),1),((4,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((0,2),2),((3,0),3)]) .empty .empty))
  (.node (false,[((2,1),5)])
  (.node (false,[((1,1),2),((2,1),1),((3,0),1)]) .empty .empty)
  (.node (false,[((3,2),1),((4,1),2)]) .empty .empty))))
  (.node (false,[((1,0),4)])
  (.node (false,[((1,1),2)])
  (.node (false,[((0,1),3),((2,0),3)])
  (.node (false,[((2,2),1),((2,1),1)])
  (.node (false,[((3,2),1),((3,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),1),((2,1),2),((3,0),2)]) .empty .empty))
  (.node (false,[((2,1),4)])
  (.node (false,[((2,1),3),((3,0),1)])
  (.node (true,[((3,2),1),((3,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((3,2),1),((3,1),1)]) .empty .empty)))
  (.node (false,[((1,1),3),((1,0),1)])
  (.node (false,[((1,1),3),((1,0),4)])
  (.node (false,[((1,1),1),((2,1),1),((3,0),1)])
  (.node (false,[((2,2),2),((3,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,2),1),((2,1),4)]) .empty .empty))
  (.node (false,[((2,1),3),((2,0),2)])
  (.node (true,[((2,0),2)]) .empty .empty)
  (.node (false,[((3,1),1),((3,0),2)]) .empty .empty))))))
  (.node (false,[((0,0),3)])
  (.node (false,[((0,0),5)])
  (.node (false,[((0,0),9)])
  (.node (false,[((1,0),7)])
  (.node (false,[((1,1),2),((1,0),3)])
  (.node (false,[((1,1),4),((2,0),2)])
  (.node (false,[((1,2),1),((3,1),2)]) .empty .empty)
  .empty)
  (.node (false,[((2,2),2),((3,1),3)]) .empty .empty))
  (.node (false,[((1,1),6),((1,0),1)])
  (.node (false,[((1,2),1),((2,1),2)])
  (.node (false,[((1,1),1),((3,1),2)]) .empty .empty)
  .empty)
  (.node (true,[((2,2),1),((2,1),1),((2,0),2)]) .empty .empty)))
  (.node (false,[((1,1),2),((1,0),1)])
  (.node (false,[((1,1),5),((1,0),1)])
  (.node (false,[((2,2),1),((2,0),1)])
  (.node (false,[((2,2),1),((3,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((0,2),1),((1,1),1),((3,0),3)]) .empty .empty))
  (.node (false,[((2,1),2),((2,0),2)])
  (.node (false,[((1,2),1),((2,0),3)]) .empty .empty)
  (.node (false,[((3,0),2)]) .empty .empty))))
  (.node (false,[((1,0),3)])
  (.node (false,[((0,1),1),((2,0),1)])
  (.node (false,[((0,1),2),((1,1),4)])
  (.node (false,[((3,1),2)])
  (.node (false,[((2,2),1),((3,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),1),((2,1),1),((3,0),3)]) .empty .empty))
  (.node (false,[((2,1),1),((2,0),2)])
  (.node (false,[((2,1),2),((3,0),2)])
  (.node (true,[((2,2),1),((3,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((3,2),1),((4,1),1)]) .empty .empty)))
  (.node (false,[((1,1),2),((1,0),2)])
  (.node (false,[((0,1),3),((2,0),4)])
  (.node (false,[((1,1),1),((3,0),2)])
  (.node (true,[((3,1),1),((3,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),2),((2,1),3)]) .empty .empty))
  (.node (false,[((2,1),2),((2,0),3)])
  (.node (false,[((2,2),1),((2,1),1),((2,0),2)]) .empty .empty)
  (.node (false,[((3,0),3)]) .empty .empty)))))
  (.node (false,[((0,0),7)])
  (.node (false,[((1,0),1)])
  (.node (false,[((1,1),1)])
  (.node (false,[((1,1),4),((1,0),1)])
  (.node (false,[((1,2),1)])
  (.node (false,[((3,1),1),((4,1),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,2),1),((2,1),3)]) .empty .empty))
  (.node (false,[((2,1),2)])
  (.node (false,[((3,0),4)])
  (.node (false,[((2,1),2),((4,0),1)]) .empty .empty)
  .empty)
  (.node (true,[((2,2),1),((2,1),2),((2,0),1)]) .empty .empty)))
  (.node (false,[((1,1),4)])
  (.node (false,[((1,1),7)])
  (.node (true,[((2,1),2)])
  (.node (true,[((1,1),1),((4,1),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),2),((2,1),1),((3,0),2)]) .empty .empty))
  (.node (false,[((2,0),5)])
  (.node (false,[((1,1),2),((2,1),2)]) .empty .empty)
  (.node (true,[((3,1),2)]) .empty .empty))))
  (.node (false,[((1,0),5)])
  (.node (false,[((2,0),3)])
  (.node (false,[((1,1),3),((1,0),3)])
  (.node (false,[((1,1),1),((2,1),1)])
  (.node (false,[((1,1),1),((4,0),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),1),((2,1),3),((3,0),1)]) .empty .empty))
  (.node (false,[((1,1),1),((3,0),3)])
  (.node (false,[((1,2),1),((2,1),3)])
  (.node (false,[((3,2),1)]) .empty .empty)
  .empty)
  (.node (false,[((1,1),1),((4,1),1)]) .empty .empty)))
  (.node (false,[((1,1),5)])
  (.node (false,[((1,1),4),((1,0),3)])
  (.node (false,[((1,1),1),((2,1),2)])
  (.node (false,[((1,1),1),((4,0),2)]) .empty .empty)
  .empty)
  (.node (false,[((1,2),2),((2,1),2),((3,0),1)]) .empty .empty))
  (.node (false,[((1,1),2),((2,0),4)])
  (.node (false,[((2,2),1),((2,1),2),((2,0),1)]) .empty .empty)
  (.node (false,[((1,2),1),((4,0),2)]) .empty .empty)))))))
def nwF3_64WTree : BinTree (List ℕ) :=
  (.node [0]
  (.node [608174081,604241921]
  (.node [1279262723,1346371586,742391809,1409548291]
  (.node [2353005062,1006895105,2420115457,2487222276,2550398980,2617507845,2684616710,2751726086]
  (.node [3565160449,3632267268,3695443970,3762552835,1753219073,3561226245]
  (.node [1480851457,1476919297,5100535810,5167644674,5234753538]
  (.node [5645533187,3695706113,6111625218,5641601027,5708709891,3561226243]
  (.node [4378853377,4445962241,4366794753] .empty .empty)
  .empty)
  (.node [4508876801,4504944641] .empty .empty))
  (.node [3833594369,4098359297,7390363650,7520911874,6245843457,2021654529,3829661702]
  (.node [4370989057,4504944641,4501012993]
  (.node [4378853377,4445962241,4366532609] .empty .empty)
  .empty)
  (.node [8199865345,8665956353,9404153857,8196194305] .empty .empty)))
  (.node [3296723457,1216348161,3292790786]
  (.node [5712642050,3762814977,6178734082,6245843457,1753219073,3561226245]
  (.node [612630529,608698369]
  (.node [616824833,608698369] .empty .empty)
  .empty)
  (.node [4907597828,4903665665,8196194305,8263303170,4505207297] .empty .empty))
  (.node [7998538242,8061714433,3368026113,4572053507]
  (.node [8057520129,8053587969,8993112065,9060220929]
  (.node [0] .empty .empty)
  .empty)
  (.node [620756993,616824833] .empty .empty))))
  (.node [608436225,604504065]
  (.node [616562689,612630529]
  (.node [3565160449,5507383297,5578686465,5641601025,5708709889,3561226241]
  (.node []
  (.node [621019137,608698369] .empty .empty)
  .empty)
  (.node [4911531521,9277800962,8468561921,9332588545,4903403521] .empty .empty))
  (.node [7730364418,4370989057,4505207297]
  (.node [7998538242,8808038913,7990673409,4568121345]
  (.node [7730364418,4370989057,10075242498] .empty .empty)
  .empty)
  (.node [0] .empty .empty)))
  (.node [1279524865,1275592705,750780417,4697882626]
  (.node [3896770561,3892838401,6644039682,6711148546,6778257410,6845366274,6912475138]
  (.node [4509138945,4505206785]
  (.node [4513333249,10083106817,7730364418] .empty .empty)
  .empty)
  (.node [9471001601,5381292033,9399960065,9467068418,3427008514] .empty .empty))
  (.node [8330149889,8326217729,8460173825,8527282689,8594391553]
  (.node [7998538242,8061976577,9135456257,4572315649] .empty .empty)
  (.node [4513333249,4509401089] .empty .empty)))))
  (.node [1749026817,872677377,1816133635,1879310339,1946419204,1745092613]
  (.node []
  (.node [2353004550,1007157249,2349072386,4161011714,4228120578,4295229442,2424307713,2751726081]
  (.node [3430941185,3494379521,5309989377,1686110209,3427008516]
  (.node [0]
  (.node [4513071105,4509138945] .empty .empty)
  .empty)
  (.node [9206759938,8196194305,8263303170,4505207297] .empty .empty))
  (.node [0]
  (.node [4508876801,4505206785]
  (.node [4374659585,3305111553,4370726913] .empty .empty)
  .empty)
  (.node [8199864321,9404153857,10008133634,8195932163] .empty .empty)))
  (.node [4370726914,3293052929,4501012993]
  (.node [3561226245,3557294081,5771886593,4970775041,5037883906,4501012993]
  (.node [4513333250,7730626561,4509401601]
  (.node [4513333249,4509401089] .empty .empty)
  .empty)
  (.node [8326217729,8199865345,8456241154,8523350018,8590458882] .empty .empty))
  (.node [8133018115,4907859969,8196194817,8263303682,4505207297]
  (.node [3368026113,4777312257,9131524098,3359899650] .empty .empty)
  (.node [4513333250,4509401089,4513595393] .empty .empty))))
  (.node [3363832833,1279524865,1417674753,3359899651]
  (.node [612630529,608698369]
  (.node [3695443970,5846859779,5906104322,5838733826,5972951043,6040059907]
  (.node [616824833,612892673]
  (.node [620756993,617086977] .empty .empty)
  .empty)
  (.node [8397258754,8393326593,8665956353,8531476482,8598585346] .empty .empty))
  (.node [7797473794,4572315649,7860649986,4505207297]
  (.node [4575985665,8870952961,8934391810,4572053507]
  (.node [4513071105,4509401089] .empty .empty)
  .empty)
  (.node [621019137,617086977] .empty .empty)))
  (.node [3363831809,4773117953,4836556802,3359899651]
  (.node [3833595393,7323256321,7390364674,4030988291,4098097156,2021654529,3829661702]
  (.node [3300917249,4441767937,3292790785]
  (.node [10078912513,4508876801,10075242498] .empty .empty)
  .empty)
  (.node [4907597828,4903665665,8196194305,8263303170,4505207297] .empty .empty))
  (.node [4911530497,8397520897,8665956865,3435134977,4907597828]
  (.node [4508876801,4504944641] .empty .empty)
  (.node [4513071106,4378853377,7730364418] .empty .empty))))))
  (.node [1212154369,671350785,1208221698]
  (.node [1480589316,805568513,1543766018,1610874883,1677983748]
  (.node [2822770177,1074003969,2889875462,2956984325,3020161028,3087269893,3154378758,3221487623,2818834440]
  (.node [3833596417,3896770561,3967811588,4030988291,4098097156,2021654529,3829661702]
  (.node [3430941697,1481113601,3494117378,1686110209,3427008516]
  (.node [5712642050,3762814977,6178734082,6245843457,5708709892,3561226244]
  (.node [7730364418,7722237953,4509401089] .empty .empty)
  .empty)
  (.node [8133017603,9206759938,8129085442,9202827777,4509401601] .empty .empty))
  (.node [3833593857,7323254785,7588020737,7655129602,6380061185,5440537090,3829661702]
  (.node [4370726914,4366794753,4505206785]
  (.node [7730364418,7722237953,10071048193] .empty .empty)
  .empty)
  (.node [8199864833,8665956353,9404153857,8196194305] .empty .empty)))
  (.node [3296722945,4437573633,3292790786]
  (.node [3565158401,5779750913,6312951810,6380061185,5440537090,3561226245]
  (.node [616562689,612892673]
  (.node [616562689,612892673] .empty .empty)
  .empty)
  (.node [8325955585,8322023425,9529982977,9597091841,9664200705] .empty .empty))
  (.node [7998537730,8061976577,3368026113,4572053507]
  (.node [8061452291,8057782273,4777312257,3360161793] .empty .empty)
  (.node [620756993,616824833] .empty .empty))))
  (.node [3296723457,1216348161,3292790786]
  (.node [612368385,604241921]
  (.node [3561226245,1745354753,5771886594,4970774529,5037883394,4501012993]
  (.node [621019137,617086977]
  (.node [616824833,612892673] .empty .empty)
  .empty)
  (.node [8330149889,8326217729,8464367617,8531476481,8598585345] .empty .empty))
  (.node [4374659585,3300917249,4370726914]
  (.node [7998537730,8061976577,7994605570,4572053506]
  (.node [4509138945,4505206785] .empty .empty)
  .empty)
  (.node [621019137,617086977] .empty .empty)))
  (.node [3363832321,1279787009,1417674753,3359899651]
  (.node [3967811588,6987710468,7054819332,3959685123,7113801731,7180910595,7248019459]
  (.node [4374659585,1224736769,4366532609]
  (.node [4513071105,4509138945] .empty .empty)
  .empty)
  (.node [4907597828,3427270657,8192000513,9936830977,4505207297] .empty .empty))
  (.node [4911531009,8330412033,8397258754,3435134977,4907597828]
  (.node [7998537730,8061976577,9135456257,4572315649] .empty .empty)
  (.node [4513071106,4378853377,7730364418] .empty .empty)))))
  (.node [2017462785,939786241,2084569092,2147745795,2214854660,2281963525,2013528070]
  (.node [0]
  (.node [0]
  (.node [3430940673,5377097729,5309988865,5440537090,3427008516]
  (.node [0]
  (.node [621019137,617086977] .empty .empty)
  .empty)
  (.node [9206759938,8196194305,8263303170,4505207297] .empty .empty))
  (.node [616824833,612892673]
  (.node [4513071106,8740930049,4580179969,7797473794]
  (.node [4378853377,10142351361,4370726914] .empty .empty)
  .empty)
  (.node [8199864321,9404153857,10008133634,8196194305] .empty .empty)))
  (.node [4572053507,3360161793,4635230210,4501012993]
  (.node [6451102724,3829923841,6514278913,6581387778,4970775041,5037883906,4501012993]
  (.node [4509138945,4505206785]
  (.node [4513333249,4501012481] .empty .empty)
  .empty)
  (.node [8397258754,9735503873,8661762561,9802350594,9869459458] .empty .empty))
  (.node [4911531521,8330149889,8397258754,3435134977,4907597828]
  (.node [4572053507,3360161793,8863088642,4505206785] .empty .empty)
  (.node [4513333249,4509401089] .empty .empty))))
  (.node [3430942209,1480851457,3494117378,1686110209,3427008516]
  (.node [4374659585,3300917249,4370726914]
  (.node [5645533187,3695706113,6111625218,3762552835,1753219073,3561226245]
  (.node [612630529,608698369]
  (.node [620756993,608436225] .empty .empty)
  .empty)
  (.node [3435134977,8602517505,9404153857,9467068417,3427008513] .empty .empty))
  (.node [4575986689,7935623681,7990411265,4567859201]
  (.node [4572053507,4568121345,8863088641,4505207297]
  (.node [0] .empty .empty)
  .empty)
  (.node [621019137,608698369] .empty .empty)))
  (.node [4907597828,3427270657,4970775041,5037883906,4501012993]
  (.node [3833594881,4031250433,7390364162,7453803010,4098097156,2021654529,3829661702]
  (.node [4370726914,4366794753,4505206785]
  (.node [4513071106,4500750337,7721975809] .empty .empty)
  .empty)
  (.node [9471001089,9403891714,9399960065,9467068418,4970775041] .empty .empty))
  (.node [5511577601,5578424324,5574492673,5641601026,5708709890,3561226242]
  (.node [4575985665,8870952961,8934391810,4572315649] .empty .empty)
  (.node [4513071106,4501012481,7722237953] .empty .empty)))))))
set_option maxHeartbeats 16000000 in
theorem nwF3_64_valid : checkNonWTreeFin3 6 4 nwF3_64Table nwF3_64Table nwF3_64WTree = true :=
  by rfl

private theorem cap1_6_4_00 : cap1 6 4 0 0 = 111 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(6, 4)`, `n = 1..20` (`DDDDDDDDDNPNPPNNNNNN`). -/
theorem fin3_misere_6_4_le_20 :
    Misere3Draw 6 4 ([] : List (Fin 1)) ∧
    Misere3Draw 6 4 ([] : List (Fin 2)) ∧
    Misere3Draw 6 4 ([] : List (Fin 3)) ∧
    Misere3Draw 6 4 ([] : List (Fin 4)) ∧
    Misere3Draw 6 4 ([] : List (Fin 5)) ∧
    Misere3Draw 6 4 ([] : List (Fin 6)) ∧
    Misere3Draw 6 4 ([] : List (Fin 7)) ∧
    Misere3Draw 6 4 ([] : List (Fin 8)) ∧
    Misere3Draw 6 4 ([] : List (Fin 9)) ∧
    Misere3Win 6 4 ([] : List (Fin 10)) ∧
    Misere3Loss 6 4 ([] : List (Fin 11)) ∧
    Misere3Win 6 4 ([] : List (Fin 12)) ∧
    Misere3Loss 6 4 ([] : List (Fin 13)) ∧
    Misere3Loss 6 4 ([] : List (Fin 14)) ∧
    Misere3Win 6 4 ([] : List (Fin 15)) ∧
    Misere3Win 6 4 ([] : List (Fin 16)) ∧
    Misere3Win 6 4 ([] : List (Fin 17)) ∧
    Misere3Win 6 4 ([] : List (Fin 18)) ∧
    Misere3Win 6 4 ([] : List (Fin 19)) ∧
    Misere3Win 6 4 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_64_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 1) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 603979777) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_64_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 2) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 671088642) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_64_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 3) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 738198529) (by rfl),
   nonWFin3_draw (α := Fin 4) (by omega) (by omega) nwF3_64_valid List.nodup_nil (idx := 3) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 4) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 805306372) (by rfl),
   nonWFin3_draw (α := Fin 5) (by omega) (by omega) nwF3_64_valid List.nodup_nil (idx := 4) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 5) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h) (w := 872415237) (by rfl),
   nonWFin3_draw (α := Fin 6) (by omega) (by omega) nwF3_64_valid List.nodup_nil (idx := 5) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 6) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 939524102) (by rfl),
   nonWFin3_draw (α := Fin 7) (by omega) (by omega) nwF3_64_valid List.nodup_nil (idx := 6) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 7) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h) (w := 1006632967) (by rfl),
   nonWFin3_draw (α := Fin 8) (by omega) (by omega) nwF3_64_valid List.nodup_nil (idx := 7) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 8) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h) (w := 1073741832) (by rfl),
   nonWFin3_draw (α := Fin 9) (by omega) (by omega) nwF3_64_valid List.nodup_nil (idx := 8) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 9) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h) (w := 1140851719) (by rfl),
   pOnlyFin3_win (α := Fin 10) (by omega) (by omega) pF3_64_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 10) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 201330689) (by rfl),
   pOnlyFin3_loss (α := Fin 11) (by omega) (by omega) pF3_64_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 11) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h),
   pOnlyFin3_win (α := Fin 12) (by omega) (by omega) pF3_64_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 12) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 12)) (false, [((0, 0), 12)]) at h; exact h) (w := 268435467) (by rfl),
   pOnlyFin3_loss (α := Fin 13) (by omega) (by omega) pF3_64_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 13) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 13)) (false, [((0, 0), 13)]) at h; exact h),
   pOnlyFin3_loss (α := Fin 14) (by omega) (by omega) pF3_64_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 14) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 14)) (false, [((0, 0), 14)]) at h; exact h),
   pOnlyFin3_win (α := Fin 15) (by omega) (by omega) pF3_64_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 15) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 15)) (false, [((0, 0), 15)]) at h; exact h) (w := 335545356) (by rfl),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_64_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 16) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 16)) (false, [((0, 0), 16)]) at h; exact h) (w := 402654732) (by rfl),
   pOnlyFin3_win (α := Fin 17) (by omega) (by omega) pF3_64_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 17) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 17)) (false, [((0, 0), 17)]) at h; exact h) (w := 469764619) (by rfl),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_64_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 18) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 18)) (false, [((0, 0), 18)]) at h; exact h) (w := 536875528) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_64_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 19) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 19)) (false, [((0, 0), 19)]) at h; exact h) (w := 603982860) (by rfl),
   pOnlyFin3_win (α := Fin 20) (by omega) (by omega) pF3_64_valid List.nodup_nil (by have h := matches3_nil_fin (a := 6) (d := 4) (n := 20) (by omega) (by omega) (by omega); rw [cap1_6_4_00] at h; change Matches3 6 4 ([] : List (Fin 20)) (false, [((0, 0), 20)]) at h; exact h) (w := 671092236) (by rfl)⟩

end RunGameZ
