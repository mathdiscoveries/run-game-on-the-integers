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

def pTableHN_3_3 : BinTree BlockPos :=
  .node [] .empty .empty

def wTreeHN_3_3 : BinTree (List ℕ) :=
  .node [] .empty .empty

theorem certHN_3_3_valid : checkPTreeHalfN 3 3 pTableHN_3_3 pTableHN_3_3 wTreeHN_3_3 = true := by rfl
theorem openHN_3_3_valid : checkHalfNReply 3 3 pTableHN_3_3 [((0,0),H)] 510 = true := by rfl
theorem normal_3_3_N_first_wins : NormalWin 3 3 ([] : List ℕ) :=
  pOnlyHalfN_win (α := ℕ) (by omega) (by omega) certHN_3_3_valid
    List.nodup_nil (matchesHalfN_nil_nat (by omega) (by omega)) openHN_3_3_valid

def pTableHN_4_3 : BinTree BlockPos :=
  .node [((0,0),H)]
  (.node [((0,1),F 2)]
  (.node [] .empty .empty)
  (.empty))
  (.node [((0,1),F 1),((1,1),F 1)] .empty .empty)

def wTreeHN_4_3 : BinTree (List ℕ) :=
  .node [205521406,138413054,71303678]
  (.node [205783040]
  (.node [] .empty .empty)
  (.empty))
  (.node [205783040] .empty .empty)

theorem certHN_4_3_valid : checkPTreeHalfN 4 3 pTableHN_4_3 pTableHN_4_3 wTreeHN_4_3 = true := by rfl
theorem normal_4_3_N_second_wins : NormalLoss 4 3 ([] : List ℕ) :=
  pOnlyHalfN_loss (α := ℕ) (by omega) (by omega) certHN_4_3_valid
    List.nodup_nil (idx := 0) rfl (matchesHalfN_nil_nat (by omega) (by omega))

def pTableHN_6_3 : BinTree BlockPos :=
  .node [((0,0),H)]
  (.node [((0,1),F 4),((2,1),F 2)]
  (.node [((0,1),F 3),((1,1),F 1),((2,1),F 1)]
  (.node [((0,1),F 2),((1,1),F 2),((2,1),F 1)]
  (.node [((0,1),F 1),((1,1),F 3),((2,1),F 1)] .empty .empty)
  (.empty))
  (.node [((0,1),F 3),((1,1),F 1),((2,1),F 2)]
  (.node [((2,1),F 2)] .empty .empty)
  (.empty)))
  (.node [((0,1),F 2),((1,1),F 2),((2,1),F 2)]
  (.node [((2,1),F 2),((2,0),H)]
  (.node [((0,1),F 1),((1,1),F 3),((2,1),F 2)] .empty .empty)
  (.empty))
  (.node [((0,1),F 4),((2,0),H)]
  (.node [] .empty .empty)
  (.empty))))
  (.node [((0,1),F 4),((2,1),F 1)]
  (.node [((0,1),F 3),((1,1),F 1),((2,0),H)]
  (.node [((0,1),F 2),((1,1),F 2)]
  (.node [((0,1),F 1),((1,1),F 3)] .empty .empty)
  (.empty))
  (.node [((0,1),F 2),((1,1),F 2),((2,0),H)]
  (.node [((2,1),F 1),((3,1),F 1)] .empty .empty)
  (.empty)))
  (.node [((0,1),F 3),((1,1),F 1)]
  (.node [((0,1),F 4)]
  (.node [((2,0),H)] .empty .empty)
  (.empty))
  (.node [((0,1),F 1),((1,1),F 3),((2,0),H)] .empty .empty)))

def wTreeHN_6_3 : BinTree (List ℕ) :=
  .node [1212154366,943720446,809502206,272630782,876610046]
  (.node [1279524866]
  (.node [1279524866]
  (.node [1279524866]
  (.node [1279524866] .empty .empty)
  (.empty))
  (.node [1279524866]
  (.node [1422131200] .empty .empty)
  (.empty)))
  (.node [1279524866]
  (.node [1422131200,1287651838]
  (.node [1279524866] .empty .empty)
  (.empty))
  (.node [608436226,683672062,146801150,79692286]
  (.node [] .empty .empty)
  (.empty))))
  (.node [1279524866]
  (.node [608436226,415236606,213910014,750780926]
  (.node [1279524866]
  (.node [1279524866] .empty .empty)
  (.empty))
  (.node [608436226,549454334,482345470,348127742]
  (.node [1422131200] .empty .empty)
  (.empty)))
  (.node [1279524866]
  (.node [1279524866]
  (.node [1421869566,1354761214,1287651838] .empty .empty)
  (.empty))
  (.node [608436226,1086325246,1019216382,1153434110] .empty .empty)))

theorem certHN_6_3_valid : checkPTreeHalfN 6 3 pTableHN_6_3 pTableHN_6_3 wTreeHN_6_3 = true := by rfl
theorem normal_6_3_N_second_wins : NormalLoss 6 3 ([] : List ℕ) :=
  pOnlyHalfN_loss (α := ℕ) (by omega) (by omega) certHN_6_3_valid
    List.nodup_nil (idx := 0) rfl (matchesHalfN_nil_nat (by omega) (by omega))

def pTableHN_8_3 : BinTree BlockPos :=
  .node [((0,0),H)]
  (.node [((0,1),F 6),((2,1),F 4),((4,1),F 2)]
  (.node [((0,1),F 6),((2,1),F 4)]
  (.node [((0,1),F 6),((2,1),F 1),((4,1),F 1)]
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 3),((4,1),F 1)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 4),((4,0),H)]
  (.node [((0,1),F 6),((2,1),F 4),((4,0),H)]
  (.node [((2,1),F 2),((3,1),F 2),((4,0),H)] .empty .empty)
  (.empty))
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 2),((4,1),F 1)] .empty .empty))
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 2),((4,0),H)]
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 4)]
  (.node [((0,1),F 1),((1,1),F 5),((2,0),H)] .empty .empty)
  (.empty))
  (.node [((2,1),F 4),((4,1),F 2)] .empty .empty)))
  (.node [((0,1),F 5),((1,1),F 1)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 2)]
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 1),((4,1),F 1)]
  (.node [((2,1),F 4),((2,0),H)] .empty .empty)
  (.empty))
  (.node [((0,1),F 2),((1,1),F 4),((4,1),F 2)] .empty .empty))
  (.node [((0,1),F 3),((1,1),F 3)]
  (.node [((2,1),F 2),((3,1),F 2),((4,1),F 1)] .empty .empty)
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 3),((4,1),F 2)] .empty .empty))))
  (.node [((0,1),F 6),((4,0),H)]
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 1),((4,1),F 2)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 3)]
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 2),((4,0),H)]
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 3)] .empty .empty)
  (.empty))
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 3),((4,1),F 1)] .empty .empty))
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 3),((4,0),H)]
  (.node [((2,1),F 4),((4,0),H)]
  (.node [((2,1),F 2),((3,1),F 2)] .empty .empty)
  (.empty))
  (.node [((4,1),F 2),((4,0),H)] .empty .empty)))
  (.node [((0,1),F 6),((2,1),F 2)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 1)]
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 1)]
  (.node [((2,1),F 1),((3,1),F 3),((4,0),H)] .empty .empty)
  (.empty))
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 4),((4,1),F 2)] .empty .empty))
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 4),((4,1),F 1)]
  (.node [((2,1),F 1),((3,1),F 3)] .empty .empty)
  (.node [((2,1),F 4),((4,1),F 1)] .empty .empty)))))
  (.node [((0,1),F 6),((2,1),F 2),((4,1),F 2)]
  (.node [((0,1),F 6),((4,1),F 2)]
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 2)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 3),((4,1),F 2)]
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 2)]
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 4),((4,0),H)] .empty .empty)
  (.empty))
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 3),((4,0),H)] .empty .empty))
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 4),((4,0),H)]
  (.node [((0,1),F 2),((1,1),F 4),((4,1),F 1)]
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 4)] .empty .empty)
  (.empty))
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 2),((4,1),F 1)] .empty .empty)))
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 1),((4,0),H)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 1),((4,1),F 1)]
  (.node [((0,1),F 4),((1,1),F 2),((4,0),H)]
  (.node [((0,1),F 1),((1,1),F 5),((4,1),F 1)] .empty .empty)
  (.empty))
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 1),((4,1),F 1)] .empty .empty))
  (.node [((0,1),F 3),((1,1),F 3),((4,0),H)]
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 2),((4,1),F 2)] .empty .empty)
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 4),((4,1),F 1)] .empty .empty))))
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 4),((4,1),F 2)]
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 1)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 2),((4,1),F 2)]
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 4)]
  (.node [((2,1),F 3),((3,1),F 1),((4,0),H)] .empty .empty)
  (.empty))
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 1),((4,1),F 2)] .empty .empty))
  (.node [((0,1),F 3),((1,1),F 3),((4,1),F 2)]
  (.node [((0,1),F 6),((2,1),F 3),((4,0),H)]
  (.node [((2,0),H)] .empty .empty)
  (.empty))
  (.node [((0,1),F 4),((1,1),F 2),((4,1),F 1)] .empty .empty)))
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 3),((4,1),F 2)]
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 4),((4,0),H)]
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 1)]
  (.node [((2,1),F 3),((3,1),F 1),((4,1),F 2)] .empty .empty)
  (.empty))
  (.node [((0,1),F 5),((1,1),F 1),((4,1),F 1)] .empty .empty))
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 4),((4,0),H)]
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 2),((4,1),F 2)] .empty .empty)
  (.node [((0,1),F 6),((2,1),F 2),((4,0),H)] .empty .empty))))))
  (.node [((0,1),F 6),((2,1),F 4),((4,1),F 1)]
  (.node [((0,1),F 6),((2,1),F 3),((4,1),F 1)]
  (.node [((0,1),F 6),((2,1),F 1)]
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 2),((4,1),F 2)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 4),((4,1),F 1)]
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 3),((4,0),H)]
  (.node [((0,1),F 6),((2,1),F 1),((4,0),H)] .empty .empty)
  (.empty))
  (.node [((0,1),F 4),((1,1),F 2),((4,1),F 2)] .empty .empty))
  (.node [((0,1),F 4),((1,1),F 2),((2,0),H)]
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 1),((4,0),H)]
  (.node [((0,1),F 1),((1,1),F 5),((4,1),F 2)] .empty .empty)
  (.empty))
  (.node [((2,1),F 1),((3,1),F 3),((4,1),F 2)] .empty .empty)))
  (.node [((0,1),F 5),((1,1),F 1),((4,0),H)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 2),((4,0),H)]
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 2),((4,1),F 1)]
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 2)] .empty .empty)
  (.empty))
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 1),((4,1),F 2)] .empty .empty))
  (.node [((0,1),F 3),((1,1),F 3),((2,0),H)]
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 3),((4,0),H)] .empty .empty)
  (.node [((2,1),F 1),((3,1),F 3),((4,1),F 1)] .empty .empty))))
  (.node [((0,1),F 6),((2,0),H)]
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 1),((4,1),F 1)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 3),((4,0),H)]
  (.node [((0,1),F 2),((1,1),F 4),((2,0),H)]
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 3)] .empty .empty)
  (.empty))
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 2),((4,0),H)] .empty .empty))
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 2)]
  (.node [((0,1),F 2),((1,1),F 4),((4,0),H)]
  (.node [((0,1),F 6),((2,1),F 3),((4,1),F 2)] .empty .empty)
  (.empty))
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 2),((4,1),F 2)] .empty .empty)))
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 4),((4,1),F 1)]
  (.node [((0,1),F 6),((2,1),F 1),((4,1),F 2)]
  (.node [((4,1),F 1),((5,1),F 1)]
  (.node [((4,1),F 2)] .empty .empty)
  (.empty))
  (.node [((2,1),F 4)] .empty .empty))
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 4),((4,1),F 2)]
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 1),((4,0),H)] .empty .empty)
  (.node [((2,1),F 3),((3,1),F 1),((4,1),F 1)] .empty .empty)))))
  (.node [((0,1),F 6),((2,1),F 2),((4,1),F 1)]
  (.node [((0,1),F 6),((4,1),F 1)]
  (.node [((0,1),F 5),((1,1),F 1),((2,1),F 2),((4,0),H)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 3),((4,1),F 1)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 1),((4,0),H)]
  (.node [((2,1),F 3),((3,1),F 1)] .empty .empty)
  (.empty))
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 3),((4,1),F 1)] .empty .empty))
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 4)]
  (.node [((0,1),F 2),((1,1),F 4)]
  (.node [((4,0),H)] .empty .empty)
  (.empty))
  (.node [((0,1),F 1),((1,1),F 5),((4,0),H)] .empty .empty)))
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 4),((4,1),F 2)]
  (.node []
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 4),((4,1),F 2)]
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 1),((4,0),H)] .empty .empty)
  (.empty))
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 1)] .empty .empty))
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 3),((4,1),F 2)]
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 1),((4,1),F 1)] .empty .empty)
  (.node [((0,1),F 1),((1,1),F 5),((2,1),F 3),((4,1),F 2)] .empty .empty))))
  (.node [((0,1),F 6),((2,1),F 3)]
  (.node [((0,1),F 5),((1,1),F 1),((4,1),F 2)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 2),((4,1),F 1)]
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 1),((4,1),F 2)]
  (.node [((2,1),F 2),((3,1),F 2),((4,1),F 2)] .empty .empty)
  (.empty))
  (.node [((0,1),F 6)] .empty .empty))
  (.node [((0,1),F 3),((1,1),F 3),((4,1),F 1)]
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 1),((4,1),F 2)] .empty .empty)
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 4),((4,1),F 1)] .empty .empty)))
  (.node [((0,1),F 4),((1,1),F 2),((2,1),F 4)]
  (.node [((0,1),F 4),((1,1),F 2)]
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 3),((4,1),F 1)]
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 3)] .empty .empty)
  (.empty))
  (.node [((0,1),F 1),((1,1),F 5)] .empty .empty))
  (.node [((0,1),F 2),((1,1),F 4),((2,1),F 3)]
  (.node [((0,1),F 3),((1,1),F 3),((2,1),F 2),((4,1),F 1)] .empty .empty)
  (.node [((0,1),F 5),((1,1),F 1),((2,0),H)] .empty .empty))))))

def wTreeHN_8_3 : BinTree (List ℕ) :=
  .node [10003415550,9600764926,4567599614,3762292734,3225421310,8459912190,809501182]
  (.node [7453540356]
  (.node [7252213764]
  (.node [8258846724]
  (.node [8258846724]
  (.node [5574492164,2034237950,2168455678,1765802494]
  (.node [5574492164,222298622,155189758,88080894]
  (.node [7730364418,9885975038,5859443198,9013559806] .empty .empty)
  (.empty))
  (.node [8258846724] .empty .empty))
  (.node [5574492164,3510632958,6329205246,5993660926]
  (.node [7252213764]
  (.node [9064153092,7662993918,9273606654,6723469822,5918163454,3032482302] .empty .empty)
  (.empty))
  (.node [9408086018] .empty .empty)))
  (.node [7252213764]
  (.node [7252213764]
  (.node [8258846724]
  (.node [7730364418,5582619134] .empty .empty)
  (.empty))
  (.node [7453540356] .empty .empty))
  (.node [7252213764]
  (.node [9408086018] .empty .empty)
  (.node [7453540356] .empty .empty))))
  (.node [5574492164,6866076158,692060670,624951806]
  (.node [7453540356]
  (.node [7252213764]
  (.node [5574492164,4383048190,4852810238,7805600254]
  (.node [7252213764] .empty .empty)
  (.empty))
  (.node [8258846724] .empty .empty))
  (.node [5574492164,9550430718,6597640702,8006926846]
  (.node [7730364418,7268729342,8275362302,7470055934]
  (.node [9408086018] .empty .empty)
  (.empty))
  (.node [2839805952,9416212990] .empty .empty)))
  (.node [7252213764]
  (.node [7252213764]
  (.node [7252213764]
  (.node [7730364418,6127878654,8074035710,7537164798] .empty .empty)
  (.empty))
  (.node [7453540356] .empty .empty))
  (.node [8258846724]
  (.node [9408086018] .empty .empty)
  (.node [9408086018] .empty .empty)))))
  (.node [7453540356]
  (.node [7453540356]
  (.node [7252213764]
  (.node [7453540356]
  (.node [7252213764]
  (.node [5574492164,9751757310,1900020222,893387262] .empty .empty)
  (.empty))
  (.node [5574492164,8879342078,1027604990,1967129086] .empty .empty))
  (.node [5574492164,5322572286,7939817982,4047503870]
  (.node [8258846724]
  (.node [7252213764] .empty .empty)
  (.empty))
  (.node [8258846724] .empty .empty)))
  (.node [5574492164,1430258174,1363149310,1296040446]
  (.node [8258846724]
  (.node [5574492164,3107979774,7872709118,6463422974]
  (.node [8258846724] .empty .empty)
  (.empty))
  (.node [8258846724] .empty .empty))
  (.node [5574492164,3711959550,3644850686,3577741822]
  (.node [7453540356] .empty .empty)
  (.node [8258846724] .empty .empty))))
  (.node [7453540356]
  (.node [7252213764]
  (.node [7453540356]
  (.node [7252213764]
  (.node [7730364418,8745124350,8342471166,9483321854] .empty .empty)
  (.empty))
  (.node [7453540356] .empty .empty))
  (.node [7453540356]
  (.node [5574492164,960496126,289407486,9953083902]
  (.node [9810477566,9340717054,8535410174,8938062846,5582619134] .empty .empty)
  (.empty))
  (.node [8258846724] .empty .empty)))
  (.node [7453540356]
  (.node [5574492164,3376415230,8141144574,7201620478]
  (.node [7252213764]
  (.node [9408086018] .empty .empty)
  (.empty))
  (.node [8258846724] .empty .empty))
  (.node [5574492164,4651483646,3980395006,4987027966]
  (.node [7453540356] .empty .empty)
  (.node [5574492164,1832911358,423625214,356516350] .empty .empty))))))
  (.node [8258846724]
  (.node [8258846724]
  (.node [7252213764]
  (.node [7453540356]
  (.node [8258846724]
  (.node [5574492164,4181721598,5255463422,3913286142]
  (.node [5574492164,557842942,490734078,2973762046] .empty .empty)
  (.empty))
  (.node [7453540356] .empty .empty))
  (.node [9064153092,4911530494,4441768446,2696937982,2428502526,2092958206]
  (.node [5574492164,5054136830,4785701374,4718592510]
  (.node [7453540356] .empty .empty)
  (.empty))
  (.node [9408086018] .empty .empty)))
  (.node [5574492164,1564475902,7335838206,1497367038]
  (.node [5574492164,2638217726,2571108862,2503999998]
  (.node [8258846724]
  (.node [7252213764] .empty .empty)
  (.empty))
  (.node [7453540356] .empty .empty))
  (.node [9064153092,3837788670,6186598910,3166700030,3435135486,3300917758]
  (.node [5574492164,8812233214,6664749566,8208253438] .empty .empty)
  (.node [9408086018] .empty .empty))))
  (.node [9064153092,750780926,8602518014,8401191422,5716836862,4240441854]
  (.node [8258846724]
  (.node [5574492164,2369782270,2302673406,2235564542]
  (.node [9064153092,5649727998,5381292542,4508877310,4307550718,4106224126]
  (.node [7252213764] .empty .empty)
  (.empty))
  (.node [5574492164,9147777534,6396314110,6262096382] .empty .empty))
  (.node [7252213764]
  (.node [5574492164,5523898878,5456790014,6933185022]
  (.node [7453540356] .empty .empty)
  (.empty))
  (.node [7453540356] .empty .empty)))
  (.node [8258846724]
  (.node [7453540356]
  (.node [2839805952]
  (.node [2839805952] .empty .empty)
  (.empty))
  (.node [9408086018] .empty .empty))
  (.node [7453540356]
  (.node [5574492164,5188354558,7067402750,6798967294] .empty .empty)
  (.node [9408086018] .empty .empty)))))
  (.node [8258846724]
  (.node [8258846724]
  (.node [5574492164,1161822718,7604273662,1094713854]
  (.node [8258846724]
  (.node [5574492164,2906653182,2772435454,5792334334]
  (.node [9408086018] .empty .empty)
  (.empty))
  (.node [8258846724] .empty .empty))
  (.node [7252213764]
  (.node [7252213764]
  (.node [2839544318,5121246206,9416212990] .empty .empty)
  (.empty))
  (.node [5574492164,7402947070,9214886398,9684648446] .empty .empty)))
  (.node [7453540356]
  (.node []
  (.node [7453540356]
  (.node [5574492164,7134511614,6060769790,7000293886] .empty .empty)
  (.empty))
  (.node [7252213764] .empty .empty))
  (.node [7453540356]
  (.node [8258846724] .empty .empty)
  (.node [7453540356] .empty .empty))))
  (.node [7252213764]
  (.node [7453540356]
  (.node [8258846724]
  (.node [7453540356]
  (.node [9408086018] .empty .empty)
  (.empty))
  (.node [7252213764] .empty .empty))
  (.node [8258846724]
  (.node [7453540356] .empty .empty)
  (.node [8258846724] .empty .empty)))
  (.node [7252213764]
  (.node [7252213764]
  (.node [8258846724]
  (.node [7252213764] .empty .empty)
  (.empty))
  (.node [7252213764] .empty .empty))
  (.node [7252213764]
  (.node [8258846724] .empty .empty)
  (.node [9064153092,1623196158,1690305022,1220542974,6522143230,8669626878] .empty .empty))))))

theorem certHN_8_3_valid : checkPTreeHalfN 8 3 pTableHN_8_3 pTableHN_8_3 wTreeHN_8_3 = true := by rfl
theorem normal_8_3_N_second_wins : NormalLoss 8 3 ([] : List ℕ) :=
  pOnlyHalfN_loss (α := ℕ) (by omega) (by omega) certHN_8_3_valid
    List.nodup_nil (idx := 0) rfl (matchesHalfN_nil_nat (by omega) (by omega))

theorem normal_5_3_N_first_wins : NormalWin 5 3 ([] : List ℕ) :=
  nat_normal_lift (by omega) (by omega) normal_4_3_N_second_wins

theorem normal_7_3_N_first_wins : NormalWin 7 3 ([] : List ℕ) :=
  nat_normal_lift (by omega) (by omega) normal_6_3_N_second_wins

theorem normal_9_3_N_first_wins : NormalWin 9 3 ([] : List ℕ) :=
  nat_normal_lift (by omega) (by omega) normal_8_3_N_second_wins

end RunGameZ
