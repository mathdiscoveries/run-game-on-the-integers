/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.MaxLeanKernel

@[expose] public section

namespace RunGameZ

open BS

def pTableMN_3_3 : BinTree BlockPos :=
  .node [((0,1),F 1),((1,0),H)]
  (.node [] .empty .empty)
  (.empty)

def wTreeMN_3_3 : BinTree (List ℕ) :=
  .node [71303678,67371008,71565312]
  (.node [] .empty .empty)
  (.empty)

theorem certMN_3_3_valid : checkPTreeMisere 3 3 pTableMN_3_3 pTableMN_3_3 wTreeMN_3_3 = true := by rfl
theorem openMN_3_3_valid : checkMisereReply 3 3 pTableMN_3_3 [((0,0),H)] 1022 = true := by rfl
theorem misere_3_3_N_first_wins : MisereWin 3 3 ([] : List ℕ) :=
  pOnlyMisere_win (α := ℕ) (by omega) (by omega) certMN_3_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_nat (by omega) (by omega)) openMN_3_3_valid

def pTableMZ_4_3 : BinTree BlockPos :=
  .node [((0,1),L),((1,0),H)]
  (.node [((1,1),F 2),((2,0),H)]
  (.node [((1,1),F 1),((2,0),H)] .empty .empty)
  (.empty))
  (.node [] .empty .empty)

def wTreeMZ_4_3 : BinTree (List ℕ) :=
  .node [205521918,205521406,71303678,201849345,201849344,67631616]
  (.node [142868480,142606846,138674176,142868480]
  (.node [142606846,138674176,142868480] .empty .empty)
  (.empty))
  (.node [] .empty .empty)

theorem certMZ_4_3_valid : checkPTreeMisere 4 3 pTableMZ_4_3 pTableMZ_4_3 wTreeMZ_4_3 = true := by rfl
theorem openMZ_4_3_valid : checkMisereReply 4 3 pTableMZ_4_3 [((0,0),B)] 261118 = true := by rfl
theorem misere_4_3_Z_first_wins : MisereWin 4 3 ([] : List ℤ) :=
  pOnlyMisere_win (α := ℤ) (by omega) (by omega) certMZ_4_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_int (by omega) (by omega)) openMZ_4_3_valid

def pTableMN_4_3 : BinTree BlockPos :=
  .node [((0,1),F 2),((1,0),H)]
  (.node []
  (.node [((1,1),F 2),((2,0),H)] .empty .empty)
  (.empty))
  (.node [((1,1),F 1),((2,0),H)] .empty .empty)

def wTreeMN_4_3 : BinTree (List ℕ) :=
  .node [138412542,138413054,134479873,134479872,201588737]
  (.node []
  (.node [75759616,75497982,71565312,75759616] .empty .empty)
  (.empty))
  (.node [75497982,71565312,75759616] .empty .empty)

theorem certMN_4_3_valid : checkPTreeMisere 4 3 pTableMN_4_3 pTableMN_4_3 wTreeMN_4_3 = true := by rfl
theorem openMN_4_3_valid : checkMisereReply 4 3 pTableMN_4_3 [((0,0),H)] 1534 = true := by rfl
theorem misere_4_3_N_first_wins : MisereWin 4 3 ([] : List ℕ) :=
  pOnlyMisere_win (α := ℕ) (by omega) (by omega) certMN_4_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_nat (by omega) (by omega)) openMN_4_3_valid

def pTableMZ_5_3 : BinTree BlockPos :=
  .node [((0,1),L),((1,0),H)]
  (.node []
  (.node [((1,1),F 3),((2,0),H)] .empty .empty)
  (.node [((2,1),F 1),((3,0),H)] .empty .empty))
  (.node [((2,1),F 2),((3,0),H)]
  (.node [((1,1),F 2),((2,0),H)] .empty .empty)
  (.empty))

def wTreeMZ_5_3 : BinTree (List ℕ) :=
  .node [272631294,272630782,272630270,205521406,268958210,268958209,268958208,201849344]
  (.node []
  (.node [142606846,343933438,343933950,340000769,340000768,138674178] .empty .empty)
  (.node [79692286,75759616,79953920] .empty .empty))
  (.node [79953920,79692286,75759616,79953920]
  (.node [343933438,343933950,340000769,340000768,138674177] .empty .empty)
  (.empty))

theorem certMZ_5_3_valid : checkPTreeMisere 5 3 pTableMZ_5_3 pTableMZ_5_3 wTreeMZ_5_3 = true := by rfl
theorem openMZ_5_3_valid : checkMisereReply 5 3 pTableMZ_5_3 [((0,0),B)] 261118 = true := by rfl
theorem misere_5_3_Z_first_wins : MisereWin 5 3 ([] : List ℤ) :=
  pOnlyMisere_win (α := ℤ) (by omega) (by omega) certMZ_5_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_int (by omega) (by omega)) openMZ_5_3_valid

def pTableMN_5_3 : BinTree BlockPos :=
  .node [((0,1),F 3),((1,0),H)]
  (.node []
  (.node [((1,1),F 3),((2,0),H)] .empty .empty)
  (.node [((2,1),F 1),((3,0),H)] .empty .empty))
  (.node [((2,1),F 2),((3,0),H)]
  (.node [((1,1),F 2),((2,0),H)] .empty .empty)
  (.empty))

def wTreeMN_5_3 : BinTree (List ℕ) :=
  .node [272630270,272630782,272631294,268697602,268697601,268697600,201588738]
  (.node []
  (.node [142606846,343933438,343933950,340000769,340000768,138674178] .empty .empty)
  (.node [79692286,75759616,79953920] .empty .empty))
  (.node [79953920,79692286,75759616,79953920]
  (.node [343933438,343933950,340000769,340000768,138674177] .empty .empty)
  (.empty))

theorem certMN_5_3_valid : checkPTreeMisere 5 3 pTableMN_5_3 pTableMN_5_3 wTreeMN_5_3 = true := by rfl
theorem openMN_5_3_valid : checkMisereReply 5 3 pTableMN_5_3 [((0,0),H)] 2046 = true := by rfl
theorem misere_5_3_N_first_wins : MisereWin 5 3 ([] : List ℕ) :=
  pOnlyMisere_win (α := ℕ) (by omega) (by omega) certMN_5_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_nat (by omega) (by omega)) openMN_5_3_valid

def pTableMZ_6_3 : BinTree BlockPos :=
  .node [((0,1),L),((1,0),H)]
  (.node []
  (.node [((2,1),F 2),((3,0),H)]
  (.node [((3,1),F 2),((4,0),H)] .empty .empty)
  (.empty))
  (.node [((3,1),F 1),((4,0),H)] .empty .empty))
  (.node [((2,1),F 3),((3,0),H)]
  (.node [((1,1),F 4),((2,0),H)] .empty .empty)
  (.node [((1,1),F 3),((2,0),H)] .empty .empty))

def wTreeMZ_6_3 : BinTree (List ℕ) :=
  .node [406849534,406849022,406848510,406847998,272630270,403175939,403175938,403175937,403175936,268958208]
  (.node []
  (.node [348127742,348128254,344195073,344195072,478412801]
  (.node [84148224,83886590,79953920,84148224] .empty .empty)
  (.empty))
  (.node [83886590,79953920,84148224] .empty .empty))
  (.node [482345470,348127742,348128254,344195073,344195072,478412802]
  (.node [142606846,209715710,209716222,209716734,205783042,205783041,205783040,138674179] .empty .empty)
  (.node [209715710,209716222,209716734,205783042,205783041,205783040,138674178] .empty .empty))

theorem certMZ_6_3_valid : checkPTreeMisere 6 3 pTableMZ_6_3 pTableMZ_6_3 wTreeMZ_6_3 = true := by rfl
theorem openMZ_6_3_valid : checkMisereReply 6 3 pTableMZ_6_3 [((0,0),B)] 261118 = true := by rfl
theorem misere_6_3_Z_first_wins : MisereWin 6 3 ([] : List ℤ) :=
  pOnlyMisere_win (α := ℤ) (by omega) (by omega) certMZ_6_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_int (by omega) (by omega)) openMZ_6_3_valid

def pTableMN_6_3 : BinTree BlockPos :=
  .node [((0,1),F 4),((1,0),H)]
  (.node [((3,1),F 2),((4,0),H)]
  (.node [((1,1),F 4),((2,0),H)]
  (.node [((2,1),F 2),((3,0),H)] .empty .empty)
  (.empty))
  (.node [((1,1),F 3),((2,0),H)] .empty .empty))
  (.node []
  (.node [((3,1),F 1),((4,0),H)] .empty .empty)
  (.node [((2,1),F 3),((3,0),H)] .empty .empty))

def wTreeMN_6_3 : BinTree (List ℕ) :=
  .node [339739134,339739646,339740158,339740670,335806467,335806466,335806465,335806464,201588739]
  (.node [151257088,150995454,147062784,151257088]
  (.node [411042302,478151166,478151678,478152190,474218498,474218497,474218496,407109635]
  (.node [281018878,281019390,277086209,277086208,75759617] .empty .empty)
  (.empty))
  (.node [478151166,478151678,478152190,474218498,474218497,474218496,407109634] .empty .empty))
  (.node []
  (.node [150995454,147062784,151257088] .empty .empty)
  (.node [79692286,281018878,281019390,277086209,277086208,75759618] .empty .empty))

theorem certMN_6_3_valid : checkPTreeMisere 6 3 pTableMN_6_3 pTableMN_6_3 wTreeMN_6_3 = true := by rfl
theorem openMN_6_3_valid : checkMisereReply 6 3 pTableMN_6_3 [((0,0),H)] 2558 = true := by rfl
theorem misere_6_3_N_first_wins : MisereWin 6 3 ([] : List ℕ) :=
  pOnlyMisere_win (α := ℕ) (by omega) (by omega) certMN_6_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_nat (by omega) (by omega)) openMN_6_3_valid

def pTableMZ_7_3 : BinTree BlockPos :=
  .node [((0,1),L),((1,0),H)]
  (.node [((2,1),F 4),((3,0),H)]
  (.node []
  (.node [((1,1),F 4),((2,0),H)] .empty .empty)
  (.empty))
  (.node [((3,1),F 2),((4,0),H)]
  (.node [((2,1),F 3),((3,0),H)] .empty .empty)
  (.empty)))
  (.node [((4,1),F 2),((5,0),H)]
  (.node [((3,1),F 3),((4,0),H)]
  (.node [((4,1),F 1),((5,0),H)] .empty .empty)
  (.empty))
  (.node [((1,1),F 5),((2,0),H)] .empty .empty))

def wTreeMZ_7_3 : BinTree (List ℕ) :=
  .node [473958910,473958398,473957886,473957374,473956862,406847998,470284804,470284803,470284802,470284801,470284800,403175936]
  (.node [281018878,348127742,348128254,348128766,344195074,344195073,344195072,277086211]
  (.node []
  (.node [612368894,612369406,612369918,612370430,608436227,608436226,608436225,608436224,71565315] .empty .empty)
  (.empty))
  (.node [553648638,553649150,549715969,549715968,147062785]
  (.node [348127742,348128254,348128766,344195074,344195073,344195072,277086210] .empty .empty)
  (.empty)))
  (.node [222560256,222298622,218365952,222560256]
  (.node [150995454,553648638,553649150,549715969,549715968,147062786]
  (.node [222298622,218365952,222560256] .empty .empty)
  (.empty))
  (.node [75497982,612368894,612369406,612369918,612370430,608436227,608436226,608436225,608436224,71565316] .empty .empty))

theorem certMZ_7_3_valid : checkPTreeMisere 7 3 pTableMZ_7_3 pTableMZ_7_3 wTreeMZ_7_3 = true := by rfl
theorem openMZ_7_3_valid : checkMisereReply 7 3 pTableMZ_7_3 [((0,0),B)] 261118 = true := by rfl
theorem misere_7_3_Z_first_wins : MisereWin 7 3 ([] : List ℤ) :=
  pOnlyMisere_win (α := ℤ) (by omega) (by omega) certMZ_7_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_int (by omega) (by omega)) openMZ_7_3_valid

def pTableMN_7_3 : BinTree BlockPos :=
  .node [((0,1),F 5),((1,0),H)]
  (.node [((2,1),F 4),((3,0),H)]
  (.node []
  (.node [((1,1),F 4),((2,0),H)] .empty .empty)
  (.empty))
  (.node [((3,1),F 2),((4,0),H)]
  (.node [((2,1),F 3),((3,0),H)] .empty .empty)
  (.empty)))
  (.node [((4,1),F 2),((5,0),H)]
  (.node [((3,1),F 3),((4,0),H)]
  (.node [((4,1),F 1),((5,0),H)] .empty .empty)
  (.empty))
  (.node [((1,1),F 5),((2,0),H)] .empty .empty))

def wTreeMN_7_3 : BinTree (List ℕ) :=
  .node [473956862,473957374,473957886,473958398,473958910,470024196,470024195,470024194,470024193,470024192,402915332]
  (.node [281018878,348127742,348128254,348128766,344195074,344195073,344195072,277086211]
  (.node []
  (.node [612368894,612369406,612369918,612370430,608436227,608436226,608436225,608436224,71565315] .empty .empty)
  (.empty))
  (.node [553648638,553649150,549715969,549715968,147062785]
  (.node [348127742,348128254,348128766,344195074,344195073,344195072,277086210] .empty .empty)
  (.empty)))
  (.node [222560256,222298622,218365952,222560256]
  (.node [150995454,553648638,553649150,549715969,549715968,147062786]
  (.node [222298622,218365952,222560256] .empty .empty)
  (.empty))
  (.node [75497982,612368894,612369406,612369918,612370430,608436227,608436226,608436225,608436224,71565316] .empty .empty))

theorem certMN_7_3_valid : checkPTreeMisere 7 3 pTableMN_7_3 pTableMN_7_3 wTreeMN_7_3 = true := by rfl
theorem openMN_7_3_valid : checkMisereReply 7 3 pTableMN_7_3 [((0,0),H)] 3070 = true := by rfl
theorem misere_7_3_N_first_wins : MisereWin 7 3 ([] : List ℕ) :=
  pOnlyMisere_win (α := ℕ) (by omega) (by omega) certMN_7_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_nat (by omega) (by omega)) openMN_7_3_valid

def pTableMZ_8_3 : BinTree BlockPos :=
  .node [((0,1),L),((1,0),H)]
  (.node [((3,1),F 4),((4,0),H)]
  (.node []
  (.node [((1,1),F 6),((2,0),H)] .empty .empty)
  (.node [((1,1),F 5),((2,0),H)] .empty .empty))
  (.node [((4,1),F 2),((5,0),H)]
  (.node [((3,1),F 3),((4,0),H)] .empty .empty)
  (.empty)))
  (.node [((5,1),F 1),((6,0),H)]
  (.node [((4,1),F 3),((5,0),H)]
  (.node [((2,1),F 4),((3,0),H)] .empty .empty)
  (.empty))
  (.node [((2,1),F 5),((3,0),H)]
  (.node [((5,1),F 2),((6,0),H)] .empty .empty)
  (.empty)))

def wTreeMZ_8_3 : BinTree (List ℕ) :=
  .node [742394878,742394366,742393854,742393342,742392830,742392318,473956862,738720261,738720260,738720259,738720258,738720257,738720256,470284800]
  (.node [285213182,352322046,352322558,352323070,348389378,348389377,348389376,281280515]
  (.node []
  (.node [411042302,545260030,545260542,545261054,545261566,545262078,541327364,541327363,541327362,541327361,541327360,407109637] .empty .empty)
  (.node [545260030,545260542,545261054,545261566,545262078,541327364,541327363,541327362,541327361,541327360,407109636] .empty .empty))
  (.node [155189758,155190270,151257089,151257088,688128001]
  (.node [352322046,352322558,352323070,348389378,348389377,348389376,281280514] .empty .empty)
  (.empty)))
  (.node [226492926,222560256,226754560]
  (.node [692060670,155189758,155190270,151257089,151257088,688128002]
  (.node [616563198,616563710,616564222,616564734,612630531,612630530,612630529,612630528,75759619] .empty .empty)
  (.empty))
  (.node [79692286,616563198,616563710,616564222,616564734,612630531,612630530,612630529,612630528,75759620]
  (.node [226754560,226492926,222560256,226754560] .empty .empty)
  (.empty)))

theorem certMZ_8_3_valid : checkPTreeMisere 8 3 pTableMZ_8_3 pTableMZ_8_3 wTreeMZ_8_3 = true := by rfl
theorem openMZ_8_3_valid : checkMisereReply 8 3 pTableMZ_8_3 [((0,0),B)] 261118 = true := by rfl
theorem misere_8_3_Z_first_wins : MisereWin 8 3 ([] : List ℤ) :=
  pOnlyMisere_win (α := ℤ) (by omega) (by omega) certMZ_8_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_int (by omega) (by omega)) openMZ_8_3_valid

def pTableMN_8_3 : BinTree BlockPos :=
  .node [((0,1),F 6),((1,0),H)]
  (.node [((3,1),F 4),((4,0),H)]
  (.node [((5,1),F 2),((6,0),H)]
  (.node [((2,1),F 5),((3,0),H)] .empty .empty)
  (.node [((2,1),F 4),((3,0),H)] .empty .empty))
  (.node [((4,1),F 3),((5,0),H)]
  (.node [((5,1),F 1),((6,0),H)] .empty .empty)
  (.empty)))
  (.node [((3,1),F 3),((4,0),H)]
  (.node [((1,1),F 5),((2,0),H)]
  (.node [] .empty .empty)
  (.empty))
  (.node [((4,1),F 2),((5,0),H)]
  (.node [((1,1),F 6),((2,0),H)] .empty .empty)
  (.empty)))

def wTreeMN_8_3 : BinTree (List ℕ) :=
  .node [272630270,272630782,272631294,272631806,272632318,272632830,268697605,268697604,268697603,268697602,268697601,268697600,671350789]
  (.node [352322046,419430910,419431422,419431934,415498242,415498241,415498240,348389379]
  (.node [562298880,562037246,558104576,562298880]
  (.node [79692286,146801150,146801662,146802174,146802686,142868483,142868482,142868481,142868480,75759620] .empty .empty)
  (.node [146801150,146801662,146802174,146802686,142868483,142868482,142868481,142868480,75759619] .empty .empty))
  (.node [222298622,624951806,624952318,621019137,621019136,218365954]
  (.node [562037246,558104576,562298880] .empty .empty)
  (.empty)))
  (.node [419430910,419431422,419431934,415498242,415498241,415498240,348389378]
  (.node [746586622,746587134,746587646,746588158,746588670,742653956,742653955,742653954,742653953,742653952,474218500]
  (.node [] .empty .empty)
  (.empty))
  (.node [624951806,624952318,621019137,621019136,218365953]
  (.node [478151166,746586622,746587134,746587646,746588158,746588670,742653956,742653955,742653954,742653953,742653952,474218501] .empty .empty)
  (.empty)))

theorem certMN_8_3_valid : checkPTreeMisere 8 3 pTableMN_8_3 pTableMN_8_3 wTreeMN_8_3 = true := by rfl
theorem openMN_8_3_valid : checkMisereReply 8 3 pTableMN_8_3 [((0,0),H)] 3582 = true := by rfl
theorem misere_8_3_N_first_wins : MisereWin 8 3 ([] : List ℕ) :=
  pOnlyMisere_win (α := ℕ) (by omega) (by omega) certMN_8_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_nat (by omega) (by omega)) openMN_8_3_valid

def pTableMZ_9_3 : BinTree BlockPos :=
  .node [((0,1),L),((1,0),H)]
  (.node [((3,1),F 5),((4,0),H)]
  (.node [((5,1),F 3),((6,0),H)]
  (.node [((5,1),F 2),((6,0),H)] .empty .empty)
  (.node [((4,1),F 3),((5,0),H)] .empty .empty))
  (.node []
  (.node [((3,1),F 4),((4,0),H)] .empty .empty)
  (.node [((2,1),F 5),((3,0),H)] .empty .empty)))
  (.node [((6,1),F 2),((7,0),H)]
  (.node [((4,1),F 4),((5,0),H)]
  (.node [((2,1),F 6),((3,0),H)] .empty .empty)
  (.node [((1,1),F 7),((2,0),H)] .empty .empty))
  (.node [((6,1),F 1),((7,0),H)]
  (.node [((1,1),F 6),((2,0),H)] .empty .empty)
  (.empty)))

def wTreeMZ_9_3 : BinTree (List ℕ) :=
  .node [675286526,675286014,675285502,675284990,675284478,675283966,675283454,809501182,671611398,671611397,671611396,671611395,671611394,671611393,671611392,805829120]
  (.node [285213182,754975230,754975742,754976254,754976766,751042563,751042562,751042561,751042560,281280516]
  (.node [159384062,427819518,427820030,423886849,423886848,155451394]
  (.node [427819518,427820030,423886849,423886848,155451393] .empty .empty)
  (.node [490734078,490734590,490735102,486801410,486801409,486801408,218365954] .empty .empty))
  (.node []
  (.node [754975230,754975742,754976254,754976766,751042563,751042562,751042561,751042560,281280515] .empty .empty)
  (.node [616563198,616563710,616564222,616564734,616565246,612630532,612630531,612630530,612630529,612630528,75759620] .empty .empty)))
  (.node [365166592,364904958,360972288,365166592]
  (.node [222298622,490734078,490734590,490735102,486801410,486801409,486801408,218365955]
  (.node [79692286,616563198,616563710,616564222,616564734,616565246,612630532,612630531,612630530,612630529,612630528,75759621] .empty .empty)
  (.node [545260030,880804350,880804862,880805374,880805886,880806398,880806910,876871685,876871684,876871683,876871682,876871681,876871680,541327366] .empty .empty))
  (.node [364904958,360972288,365166592]
  (.node [880804350,880804862,880805374,880805886,880806398,880806910,876871685,876871684,876871683,876871682,876871681,876871680,541327365] .empty .empty)
  (.empty)))

theorem certMZ_9_3_valid : checkPTreeMisere 9 3 pTableMZ_9_3 pTableMZ_9_3 wTreeMZ_9_3 = true := by rfl
theorem openMZ_9_3_valid : checkMisereReply 9 3 pTableMZ_9_3 [((0,0),B)] 261118 = true := by rfl
theorem misere_9_3_Z_first_wins : MisereWin 9 3 ([] : List ℤ) :=
  pOnlyMisere_win (α := ℤ) (by omega) (by omega) certMZ_9_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_int (by omega) (by omega)) openMZ_9_3_valid

def pTableMN_9_3 : BinTree BlockPos :=
  .node [((0,1),F 7),((1,0),H)]
  (.node [((3,1),F 5),((4,0),H)]
  (.node [((6,1),F 1),((7,0),H)]
  (.node [((2,1),F 6),((3,0),H)] .empty .empty)
  (.node [((1,1),F 7),((2,0),H)] .empty .empty))
  (.node [((5,1),F 3),((6,0),H)]
  (.node [((1,1),F 6),((2,0),H)] .empty .empty)
  (.node [] .empty .empty)))
  (.node [((6,1),F 2),((7,0),H)]
  (.node [((4,1),F 4),((5,0),H)]
  (.node [((3,1),F 4),((4,0),H)] .empty .empty)
  (.node [((2,1),F 5),((3,0),H)] .empty .empty))
  (.node [((5,1),F 2),((6,0),H)]
  (.node [((4,1),F 3),((5,0),H)] .empty .empty)
  (.empty)))

def wTreeMN_9_3 : BinTree (List ℕ) :=
  .node [608174590,608175102,608175614,608176126,608176638,608177150,608177662,604241926,604241925,604241924,604241923,604241922,604241921,604241920,738459654]
  (.node [285213182,687866366,687866878,687867390,687867902,683933699,683933698,683933697,683933696,281280516]
  (.node [901775870,897843200,902037504]
  (.node [79692286,549454334,549454846,549455358,549455870,549456382,545521668,545521667,545521666,545521665,545521664,75759621] .empty .empty)
  (.node [478151166,813695486,813695998,813696510,813697022,813697534,813698046,809762821,809762820,809762819,809762818,809762817,809762816,474218502] .empty .empty))
  (.node [159384062,226492926,226493438,222560257,222560256,155451394]
  (.node [813695486,813695998,813696510,813697022,813697534,813698046,809762821,809762820,809762819,809762818,809762817,809762816,474218501] .empty .empty)
  (.node [] .empty .empty)))
  (.node [902037504,901775870,897843200,902037504]
  (.node [356516350,423625214,423625726,423626238,419692546,419692545,419692544,352583683]
  (.node [687866366,687866878,687867390,687867902,683933699,683933698,683933697,683933696,281280515] .empty .empty)
  (.node [549454334,549454846,549455358,549455870,549456382,545521668,545521667,545521666,545521665,545521664,75759620] .empty .empty))
  (.node [226492926,226493438,222560257,222560256,155451393]
  (.node [423625214,423625726,423626238,419692546,419692545,419692544,352583682] .empty .empty)
  (.empty)))

theorem certMN_9_3_valid : checkPTreeMisere 9 3 pTableMN_9_3 pTableMN_9_3 wTreeMN_9_3 = true := by rfl
theorem openMN_9_3_valid : checkMisereReply 9 3 pTableMN_9_3 [((0,0),H)] 4094 = true := by rfl
theorem misere_9_3_N_first_wins : MisereWin 9 3 ([] : List ℕ) :=
  pOnlyMisere_win (α := ℕ) (by omega) (by omega) certMN_9_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_nat (by omega) (by omega)) openMN_9_3_valid

def pTableMZ_10_3 : BinTree BlockPos :=
  .node [((0,1),L),((1,0),H)]
  (.node [((1,1),F 8),((2,0),H)]
  (.node [((4,1),F 5),((5,0),H)]
  (.node [((6,1),F 3),((7,0),H)]
  (.node [((1,1),F 7),((2,0),H)] .empty .empty)
  (.empty))
  (.node [((5,1),F 3),((6,0),H)] .empty .empty))
  (.node [((7,1),F 2),((8,0),H)]
  (.node [] .empty .empty)
  (.node [((2,1),F 7),((3,0),H)] .empty .empty)))
  (.node [((3,1),F 6),((4,0),H)]
  (.node [((5,1),F 4),((6,0),H)]
  (.node [((6,1),F 2),((7,0),H)] .empty .empty)
  (.node [((2,1),F 6),((3,0),H)] .empty .empty))
  (.node [((7,1),F 1),((8,0),H)]
  (.node [((4,1),F 4),((5,0),H)] .empty .empty)
  (.node [((3,1),F 5),((4,0),H)] .empty .empty)))

def wTreeMZ_10_3 : BinTree (List ℕ) :=
  .node [1010831358,1010830846,1010830334,1010829822,1010829310,1010828798,1010828286,1010827774,71303678,1007155719,1007155718,1007155717,1007155716,1007155715,1007155714,1007155713,1007155712,67631616]
  (.node [880804350,813695486,813695998,813696510,813697022,813697534,813698046,813698558,809762822,809762821,809762820,809762819,809762818,809762817,809762816,876871687]
  (.node [289407486,759169534,759170046,759170558,759171070,755236867,755236866,755236865,755236864,285474820]
  (.node [364904958,432013822,432014334,428081153,428081152,360972290]
  (.node [813695486,813695998,813696510,813697022,813697534,813698046,813698558,809762822,809762821,809762820,809762819,809762818,809762817,809762816,876871686] .empty .empty)
  (.empty))
  (.node [562037246,562037758,562038270,558104578,558104577,558104576,490995714] .empty .empty))
  (.node [637796352,637534718,633602048,637796352]
  (.node [] .empty .empty)
  (.node [146801150,952107518,952108030,952108542,952109054,952109566,952110078,948174853,948174852,948174851,948174850,948174849,948174848,142868486] .empty .empty)))
  (.node [218104318,687866366,687866878,687867390,687867902,687868414,683933700,683933699,683933698,683933697,683933696,214171653]
  (.node [494928382,562037246,562037758,562038270,558104578,558104577,558104576,490995715]
  (.node [432013822,432014334,428081153,428081152,360972289] .empty .empty)
  (.node [952107518,952108030,952108542,952109054,952109566,952110078,948174853,948174852,948174851,948174850,948174849,948174848,142868485] .empty .empty))
  (.node [637534718,633602048,637796352]
  (.node [759169534,759170046,759170558,759171070,755236867,755236866,755236865,755236864,285474819] .empty .empty)
  (.node [687866366,687866878,687867390,687867902,687868414,683933700,683933699,683933698,683933697,683933696,214171652] .empty .empty)))

theorem certMZ_10_3_valid : checkPTreeMisere 10 3 pTableMZ_10_3 pTableMZ_10_3 wTreeMZ_10_3 = true := by rfl
theorem openMZ_10_3_valid : checkMisereReply 10 3 pTableMZ_10_3 [((0,0),B)] 261118 = true := by rfl
theorem misere_10_3_Z_first_wins : MisereWin 10 3 ([] : List ℤ) :=
  pOnlyMisere_win (α := ℤ) (by omega) (by omega) certMZ_10_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_int (by omega) (by omega)) openMZ_10_3_valid

def pTableMN_10_3 : BinTree BlockPos :=
  .node [((0,1),F 8),((1,0),H)]
  (.node [((1,1),F 8),((2,0),H)]
  (.node [((4,1),F 5),((5,0),H)]
  (.node [((6,1),F 3),((7,0),H)]
  (.node [((2,1),F 6),((3,0),H)] .empty .empty)
  (.empty))
  (.node [((3,1),F 5),((4,0),H)] .empty .empty))
  (.node [((7,1),F 2),((8,0),H)]
  (.node [((1,1),F 7),((2,0),H)] .empty .empty)
  (.node [((4,1),F 4),((5,0),H)] .empty .empty)))
  (.node [((3,1),F 6),((4,0),H)]
  (.node [((5,1),F 4),((6,0),H)]
  (.node [((6,1),F 2),((7,0),H)] .empty .empty)
  (.node [] .empty .empty))
  (.node [((7,1),F 1),((8,0),H)]
  (.node [((2,1),F 7),((3,0),H)] .empty .empty)
  (.node [((5,1),F 3),((6,0),H)] .empty .empty)))

def wTreeMN_10_3 : BinTree (List ℕ) :=
  .node [608174590,608175102,608175614,608176126,608176638,608177150,608177662,608178174,604241927,604241926,604241925,604241924,604241923,604241922,604241921,604241920,67371015]
  (.node [679477758,1015022078,1015022590,1015023102,1015023614,1015024126,1015024638,1015025150,1011089414,1011089413,1011089412,1011089411,1011089410,1011089409,1011089408,675545095]
  (.node [289407486,960496126,960496638,960497150,960497662,956563459,956563458,956563457,956563456,285474820]
  (.node [364904958,432013822,432014334,428081153,428081152,360972290]
  (.node [750780926,750781438,750781950,750782462,750782974,750783486,746848261,746848260,746848259,746848258,746848257,746848256,142868485] .empty .empty)
  (.empty))
  (.node [889192958,889193470,889193982,889194494,889195006,885260292,885260291,885260290,885260289,885260288,214171652] .empty .empty))
  (.node [839122944,838861310,834928640,839122944]
  (.node [1015022078,1015022590,1015023102,1015023614,1015024126,1015024638,1015025150,1011089414,1011089413,1011089412,1011089411,1011089410,1011089409,1011089408,675545094] .empty .empty)
  (.node [960496126,960496638,960497150,960497662,956563459,956563458,956563457,956563456,285474819] .empty .empty)))
  (.node [218104318,889192958,889193470,889193982,889194494,889195006,885260292,885260291,885260290,885260289,885260288,214171653]
  (.node [494928382,562037246,562037758,562038270,558104578,558104577,558104576,490995715]
  (.node [432013822,432014334,428081153,428081152,360972289] .empty .empty)
  (.node [] .empty .empty))
  (.node [838861310,834928640,839122944]
  (.node [146801150,750780926,750781438,750781950,750782462,750782974,750783486,746848261,746848260,746848259,746848258,746848257,746848256,142868486] .empty .empty)
  (.node [562037246,562037758,562038270,558104578,558104577,558104576,490995714] .empty .empty)))

theorem certMN_10_3_valid : checkPTreeMisere 10 3 pTableMN_10_3 pTableMN_10_3 wTreeMN_10_3 = true := by rfl
theorem openMN_10_3_valid : checkMisereReply 10 3 pTableMN_10_3 [((0,0),H)] 4606 = true := by rfl
theorem misere_10_3_N_first_wins : MisereWin 10 3 ([] : List ℕ) :=
  pOnlyMisere_win (α := ℕ) (by omega) (by omega) certMN_10_3_valid
    List.nodup_nil (not_isTerminal_nil (by omega) (by omega)) (matches_nil_nat (by omega) (by omega)) openMN_10_3_valid

theorem normal_4_4_Z_first_wins : NormalWin 4 4 ([] : List ℤ) :=
  (normal_iff_misere_nil (α := ℤ) (a := 4) (d := 4) (by omega) (by omega)).1.mpr
    misere_3_3_Z_first_wins

theorem normal_5_4_Z_first_wins : NormalWin 5 4 ([] : List ℤ) :=
  (normal_iff_misere_nil (α := ℤ) (a := 5) (d := 4) (by omega) (by omega)).1.mpr
    misere_4_3_Z_first_wins

theorem normal_6_4_Z_first_wins : NormalWin 6 4 ([] : List ℤ) :=
  (normal_iff_misere_nil (α := ℤ) (a := 6) (d := 4) (by omega) (by omega)).1.mpr
    misere_5_3_Z_first_wins

theorem normal_7_4_Z_first_wins : NormalWin 7 4 ([] : List ℤ) :=
  (normal_iff_misere_nil (α := ℤ) (a := 7) (d := 4) (by omega) (by omega)).1.mpr
    misere_6_3_Z_first_wins

theorem normal_8_4_Z_first_wins : NormalWin 8 4 ([] : List ℤ) :=
  (normal_iff_misere_nil (α := ℤ) (a := 8) (d := 4) (by omega) (by omega)).1.mpr
    misere_7_3_Z_first_wins

end RunGameZ
