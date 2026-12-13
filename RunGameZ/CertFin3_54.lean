/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.FiniteTable3Val
public import RunGameZ.CertFin3_54PTable
public import RunGameZ.CertFin3_54PShard0
public import RunGameZ.CertFin3_54PShard1
public import RunGameZ.CertFin3_54PShard2
public import RunGameZ.CertFin3_54PShard3

@[expose] public section

namespace RunGameZ

set_option maxRecDepth 65536

def pF3_54WTree : BinTree (List ℕ) :=
  (.node [876610056,943718408,1010828293,1077939200,1145047552,1208223744,1279264256,1346372608,1413480960,205520896,1476658694]
  (.node [1551894018,1615069184,1682178049,1749286914,1816395779,1887436800,1950614531]
  pF3_54WS0
  pF3_54WS1)
  (.node [2017723396,2084831748,2148008448,2215117312,2282226177,2349335040,2416443905,2483552768]
  pF3_54WS2
  pF3_54WS3))
set_option maxHeartbeats 16000000 in
theorem pF3_54_valid : checkPTreeFin3 5 4 pF3_54Table pF3_54Table pF3_54WTree = true :=
  (checkPTreeFin3_node4 (by rfl) (by rfl) (by rfl) pF3_54Shard0_valid pF3_54Shard1_valid pF3_54Shard2_valid pF3_54Shard3_valid)

def nwF3_54Table : BinTree Fin3State :=
  (.node (false,[((0,0),1)])
  (.node (false,[((0,0),2)])
  (.node (false,[((0,0),4)])
  (.node (false,[])
  (.node (false,[((1,1),1)])
  (.node (false,[((1,1),3),((1,0),2)]) .empty .empty)
  (.node (false,[((2,2),1),((2,1),1)]) .empty .empty))
  (.node (false,[((2,0),4)])
  (.node (false,[((1,1),1),((2,0),3)]) .empty .empty)
  (.node (false,[((1,1),1),((3,1),1)]) .empty .empty)))
  (.node (false,[((1,0),4)])
  (.node (false,[((2,0),3)])
  (.node (false,[((2,1),1)]) .empty .empty)
  (.node (true,[((2,0),2)]) .empty .empty))
  (.node (false,[((1,1),4)])
  (.node (false,[((3,1),1)]) .empty .empty)
  .empty)))
  (.node (false,[((0,0),6)])
  (.node (false,[((1,0),2)])
  (.node (false,[((0,1),2)])
  (.node (false,[((1,1),5)]) .empty .empty)
  (.node (true,[((2,1),2)]) .empty .empty))
  (.node (false,[((1,1),2),((1,0),2)])
  (.node (false,[((1,1),3),((2,0),1)]) .empty .empty)
  (.node (false,[((2,1),1),((2,0),1)]) .empty .empty)))
  (.node (false,[((0,1),1),((1,0),5)])
  (.node (false,[((0,1),3)])
  (.node (false,[((2,1),3)]) .empty .empty)
  (.node (true,[((1,2),1),((1,1),1)]) .empty .empty))
  (.node (false,[((1,1),1),((1,0),4)])
  (.node (false,[((2,2),1),((3,1),1)]) .empty .empty)
  .empty))))
  (.node (false,[((0,0),3)])
  (.node (false,[((0,0),5)])
  (.node (false,[((1,0),1)])
  (.node (false,[((2,0),2)])
  (.node (false,[((0,1),5)]) .empty .empty)
  (.node (true,[((2,1),1),((3,1),1)]) .empty .empty))
  (.node (false,[((1,1),1),((1,0),3)])
  (.node (false,[((1,1),2),((2,0),2)]) .empty .empty)
  (.node (false,[((2,1),1),((3,0),1)]) .empty .empty)))
  (.node (false,[((1,0),5)])
  (.node (false,[((1,1),1),((1,0),2)])
  (.node (false,[((2,1),2)]) .empty .empty)
  (.node (true,[((1,1),2)]) .empty .empty))
  (.node (false,[((2,0),5)])
  (.node (false,[((2,1),1),((3,1),1)]) .empty .empty)
  .empty)))
  (.node (false,[((0,0),7)])
  (.node (false,[((1,0),3)])
  (.node (false,[((1,1),2)])
  (.node (false,[((3,0),1)]) .empty .empty)
  (.node (false,[((2,2),1),((3,1),2)]) .empty .empty))
  (.node (false,[((0,1),4)])
  (.node (true,[]) .empty .empty)
  (.node (false,[((2,2),1),((2,0),1)]) .empty .empty)))
  (.node (false,[((2,0),1)])
  (.node (false,[((1,1),3)])
  (.node (false,[((2,1),1),((2,0),2)]) .empty .empty)
  (.node (true,[((2,2),1),((2,1),1)]) .empty .empty))
  (.node (false,[((1,1),2),((1,0),3)])
  (.node (false,[((1,2),1),((1,1),1)]) .empty .empty)
  .empty)))))
def nwF3_54WTree : BinTree (List ℕ) :=
  (.node [0]
  (.node [473956353,470024193]
  (.node [1077936131,604241921,1145044993,1208221699]
  (.node []
  (.node [0]
  (.node [2491417089,2554855425,3427271169,1484783617,2487484420] .empty .empty)
  (.node [482607105,478674945] .empty .empty))
  (.node [2831155202,2965373441,2428502017,3028550146]
  (.node [2424308737,3703570945,3762552833,2420375553] .empty .empty)
  (.node [482607105,474480641] .empty .empty)))
  (.node [2424308737,1078198273,1216348161,2420375555]
  (.node [2831155202,2290352129,2894331906]
  (.node [0] .empty .empty)
  (.node [2831155201,2827223041] .empty .empty))
  (.node [3028550146,2420637697,3158835202,2823291393]
  (.node [0] .empty .empty)
  .empty)))
  (.node [1547698181,738459649,1610874882,1677983747,1749024769,1812201477]
  (.node [478150657,474218497]
  (.node [474218497,470286337]
  (.node [3364094467,2487746561,3293053441,3628597762,2823291393] .empty .empty)
  (.node [2831417345,2827485185] .empty .empty))
  (.node [2424308225,1078460417,1216348161,2420375555]
  (.node [2424307713,3829923841,3897032706,2420375555] .empty .empty)
  (.node [482344961,478412801] .empty .empty)))
  (.node [1547698181,1543766017,2617507841,2684616705,2751725569,1812201473]
  (.node [2353266690,1007157249,2819097089]
  (.node [2831417346,2894594049,2827485697] .empty .empty)
  (.node [2827223041,2823290881] .empty .empty))
  (.node [2491418113,1279524865,2554593282,1484783617,2487484420]
  (.node [482607105,478674945] .empty .empty)
  .empty))))
  (.node [943718402,537133057,1006895106]
  (.node [1279262724,671350785,1342439426,1413480449,1476657156]
  (.node [0]
  (.node [482344961,478412801]
  (.node [2487484420,1476919297,3490185729,3557294594,2819097089] .empty .empty)
  (.node [2831417345,2827485185] .empty .empty))
  (.node [2424308737,1078198273,1216348161,2420375555]
  (.node [3766484994,1078460417,3762552834,2420375554] .empty .empty)
  (.node [482344961,478412801] .empty .empty)))
  (.node [2491418113,1279524865,2554593282,1484783617,2487484420]
  (.node [2290089986,943980545,2353266690]
  (.node [482607105,478674945] .empty .empty)
  (.node [2827223041,2823290881] .empty .empty))
  (.node [2831155202,3233808898,3300917250,2495610881,3364094467]
  (.node [482607105,478674945] .empty .empty)
  .empty)))
  (.node [1883242502,805568513,1946419202,2013528067,2080636932,2151677953,2214854662]
  (.node [2290089986,943980545,2353266690]
  (.node [478412801,474480641]
  (.node [0] .empty .empty)
  (.node [2831417346,2827485185,2831679489] .empty .empty))
  (.node [2420375555,1208483841,3087532034,2819097089]
  (.node [] .empty .empty)
  (.node [482344961,478674945] .empty .empty)))
  (.node [0]
  (.node [2894331906,2353528833,2823291393]
  (.node [2831155202,2290352129,2894331906] .empty .empty)
  (.node [2831417345,2827485185] .empty .empty))
  (.node [2491417601,1279787009,2554593282,1484783617,2487484420]
  (.node [478412801,474480641] .empty .empty)
  .empty)))))
set_option maxHeartbeats 16000000 in
theorem nwF3_54_valid : checkNonWTreeFin3 5 4 nwF3_54Table nwF3_54Table nwF3_54WTree = true :=
  by rfl

private theorem cap1_5_4_00 : cap1 5 4 0 0 = 69 := by decide

set_option maxHeartbeats 8000000 in
/-- Complete 3-valued misère finite-deck table for `(5, 4)`, `n = 1..20` (`DDDDDDDNNNPNNNNNNNNN`). -/
theorem fin3_misere_5_4_le_20 :
    Misere3Draw 5 4 ([] : List (Fin 1)) ∧
    Misere3Draw 5 4 ([] : List (Fin 2)) ∧
    Misere3Draw 5 4 ([] : List (Fin 3)) ∧
    Misere3Draw 5 4 ([] : List (Fin 4)) ∧
    Misere3Draw 5 4 ([] : List (Fin 5)) ∧
    Misere3Draw 5 4 ([] : List (Fin 6)) ∧
    Misere3Draw 5 4 ([] : List (Fin 7)) ∧
    Misere3Win 5 4 ([] : List (Fin 8)) ∧
    Misere3Win 5 4 ([] : List (Fin 9)) ∧
    Misere3Win 5 4 ([] : List (Fin 10)) ∧
    Misere3Loss 5 4 ([] : List (Fin 11)) ∧
    Misere3Win 5 4 ([] : List (Fin 12)) ∧
    Misere3Win 5 4 ([] : List (Fin 13)) ∧
    Misere3Win 5 4 ([] : List (Fin 14)) ∧
    Misere3Win 5 4 ([] : List (Fin 15)) ∧
    Misere3Win 5 4 ([] : List (Fin 16)) ∧
    Misere3Win 5 4 ([] : List (Fin 17)) ∧
    Misere3Win 5 4 ([] : List (Fin 18)) ∧
    Misere3Win 5 4 ([] : List (Fin 19)) ∧
    Misere3Win 5 4 ([] : List (Fin 20)) :=
  ⟨nonWFin3_draw (α := Fin 1) (by omega) (by omega) nwF3_54_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 1) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 1)) (false, [((0, 0), 1)]) at h; exact h) (w := 469762049) (by rfl),
   nonWFin3_draw (α := Fin 2) (by omega) (by omega) nwF3_54_valid List.nodup_nil (idx := 1) rfl (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 2) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 2)) (false, [((0, 0), 2)]) at h; exact h) (w := 536870914) (by rfl),
   nonWFin3_draw (α := Fin 3) (by omega) (by omega) nwF3_54_valid List.nodup_nil (idx := 2) rfl (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 3) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 3)) (false, [((0, 0), 3)]) at h; exact h) (w := 603979779) (by rfl),
   nonWFin3_draw (α := Fin 4) (by omega) (by omega) nwF3_54_valid List.nodup_nil (idx := 3) rfl (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 4) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 4)) (false, [((0, 0), 4)]) at h; exact h) (w := 671088644) (by rfl),
   nonWFin3_draw (α := Fin 5) (by omega) (by omega) nwF3_54_valid List.nodup_nil (idx := 4) rfl (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 5) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 5)) (false, [((0, 0), 5)]) at h; exact h) (w := 738197509) (by rfl),
   nonWFin3_draw (α := Fin 6) (by omega) (by omega) nwF3_54_valid List.nodup_nil (idx := 5) rfl (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 6) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 6)) (false, [((0, 0), 6)]) at h; exact h) (w := 805306374) (by rfl),
   nonWFin3_draw (α := Fin 7) (by omega) (by omega) nwF3_54_valid List.nodup_nil (idx := 6) rfl (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 7) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 7)) (false, [((0, 0), 7)]) at h; exact h) (w := 872415750) (by rfl),
   pOnlyFin3_win (α := Fin 8) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 8) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 8)) (false, [((0, 0), 8)]) at h; exact h) (w := 67108871) (by rfl),
   pOnlyFin3_win (α := Fin 9) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 9) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 9)) (false, [((0, 0), 9)]) at h; exact h) (w := 134221824) (by rfl),
   pOnlyFin3_win (α := Fin 10) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 10) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 10)) (false, [((0, 0), 10)]) at h; exact h) (w := 201331200) (by rfl),
   pOnlyFin3_loss (α := Fin 11) (by omega) (by omega) pF3_54_valid List.nodup_nil (idx := 0) rfl (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 11) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 11)) (false, [((0, 0), 11)]) at h; exact h),
   pOnlyFin3_win (α := Fin 12) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 12) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 12)) (false, [((0, 0), 12)]) at h; exact h) (w := 268437511) (by rfl),
   pOnlyFin3_win (α := Fin 13) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 13) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 13)) (false, [((0, 0), 13)]) at h; exact h) (w := 335546376) (by rfl),
   pOnlyFin3_win (α := Fin 14) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 14) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 14)) (false, [((0, 0), 14)]) at h; exact h) (w := 402655241) (by rfl),
   pOnlyFin3_win (α := Fin 15) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 15) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 15)) (false, [((0, 0), 15)]) at h; exact h) (w := 469764106) (by rfl),
   pOnlyFin3_win (α := Fin 16) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 16) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 16)) (false, [((0, 0), 16)]) at h; exact h) (w := 536872971) (by rfl),
   pOnlyFin3_win (α := Fin 17) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 17) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 17)) (false, [((0, 0), 17)]) at h; exact h) (w := 603981836) (by rfl),
   pOnlyFin3_win (α := Fin 18) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 18) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 18)) (false, [((0, 0), 18)]) at h; exact h) (w := 671090701) (by rfl),
   pOnlyFin3_win (α := Fin 19) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 19) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 19)) (false, [((0, 0), 19)]) at h; exact h) (w := 738199566) (by rfl),
   pOnlyFin3_win (α := Fin 20) (by omega) (by omega) pF3_54_valid List.nodup_nil (by have h := matches3_nil_fin (a := 5) (d := 4) (n := 20) (by omega) (by omega) (by omega); rw [cap1_5_4_00] at h; change Matches3 5 4 ([] : List (Fin 20)) (false, [((0, 0), 20)]) at h; exact h) (w := 805308431) (by rfl)⟩

end RunGameZ
