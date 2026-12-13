/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.PaperDraft2

/-!
# Unified Pure-Kernel Axiom Verification Audit for `RunGameZ` (Version 2)

Prints the Lean 4 kernel axioms used by 507 explicitly listed public theorems
and lemmas of the `RunGameZ` library modules (`116` core theorems/lemmas + `313`
extension theorems/lemmas + `1` early-draft Proposition 2 (current preprint Proposition 5) alignment bundle + `77`
normal-play base-1 / `SharpFin` finite-deck theorems/lemmas = `507`
explicitly queried public theorems and lemmas of the `RunGameZ.PaperDraft2`
interface). Definitions, structures, and the 139 test and witness theorems of
`RunGameZ/Sanity.lean` are not queried. A clean pure-kernel audit must show ONLY Lean's standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) or axiom-free proofs —
NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- General game definitions, card labels, Erdős–Szekeres, determinacy, Lemma S, Nat lift, hand case (Defs.lean)
#print axioms RunGameZ.hasIncRun_zero
#print axioms RunGameZ.hasDecRun_zero
#print axioms RunGameZ.not_hasIncRun_nil
#print axioms RunGameZ.not_hasDecRun_nil
#print axioms RunGameZ.not_isTerminal_nil
#print axioms RunGameZ.hasIncRun_mono_len
#print axioms RunGameZ.hasDecRun_mono_len
#print axioms RunGameZ.hasIncRun_sublist
#print axioms RunGameZ.hasDecRun_sublist
#print axioms RunGameZ.isTerminal_sublist
#print axioms RunGameZ.le_listMax
#print axioms RunGameZ.listMax_le
#print axioms RunGameZ.exists_mem_listMax
#print axioms RunGameZ.incEnd_nil
#print axioms RunGameZ.decEnd_nil
#print axioms RunGameZ.le_incEnd_of_witness
#print axioms RunGameZ.le_decEnd_of_witness
#print axioms RunGameZ.exists_incEnd_witness
#print axioms RunGameZ.exists_decEnd_witness
#print axioms RunGameZ.incEnd_mono_card
#print axioms RunGameZ.decEnd_anti_card
#print axioms RunGameZ.sublist_append_singleton_cases
#print axioms RunGameZ.incEnd_append_singleton
#print axioms RunGameZ.decEnd_append_singleton
#print axioms RunGameZ.hasIncRun_append_singleton_iff
#print axioms RunGameZ.hasDecRun_append_singleton_iff
#print axioms RunGameZ.isTerminal_append_singleton_iff
#print axioms RunGameZ.erdos_szekeres_run
#print axioms RunGameZ.misere_not_both
#print axioms RunGameZ.not_misereWin_of_misereLoss
#print axioms RunGameZ.misere_determinacy
#print axioms RunGameZ.misereLoss_iff_not_misereWin
#print axioms RunGameZ.normal_not_both
#print axioms RunGameZ.not_normalWin_of_normalLoss
#print axioms RunGameZ.normal_determinacy
#print axioms RunGameZ.normalLoss_iff_not_normalWin
#print axioms RunGameZ.exists_gt_all
#print axioms RunGameZ.exists_lt_all
#print axioms RunGameZ.noMinMax_exists_term_of_pred_term
#print axioms RunGameZ.not_terminal_of_not_pred_terminal_append
#print axioms RunGameZ.normal_iff_misere_of_noMinMax
#print axioms RunGameZ.normal_iff_misere_nil
#print axioms RunGameZ.hasIncRun_zero_cons_shift
#print axioms RunGameZ.hasDecRun_zero_cons_shift
#print axioms RunGameZ.isTerminal_zero_cons_shift
#print axioms RunGameZ.misere_shift_zero_cons
#print axioms RunGameZ.nat_misere_lift
#print axioms RunGameZ.misere_3_3_Z_0_1_neg1_all_term
#print axioms RunGameZ.misere_3_3_Q_0_1_neg1_half_safe
#print axioms RunGameZ.misere_3_3_Z_first_wins
-- Dense-order bisimulation and Q certificate (DenseGame.lean)
#print axioms RunGameZ.fiber_order_of_ne
#print axioms RunGameZ.fiber_lt_iff
#print axioms RunGameZ.mem_insertLabel_iff
#print axioms RunGameZ.mem_insertLive_iff
#print axioms RunGameZ.mem_stepQ_foldl
#print axioms RunGameZ.exists_between_list_lt
#print axioms RunGameZ.exists_between_list_gt
#print axioms RunGameZ.fiber_dense_split
#print axioms RunGameZ.matchesQ_nil
#print axioms RunGameZ.matchesQ_append
#print axioms RunGameZ.denseCert_sound
#print axioms RunGameZ.certQ_5_4_valid
#print axioms RunGameZ.misere_5_4_Q_first_wins
#print axioms RunGameZ.normal_6_5_Q_first_wins
-- Locally finite block bisimulation and Z/N engine (BlockGame.lean)
#print axioms RunGameZ.cap_dead
#print axioms RunGameZ.cap_pos
#print axioms RunGameZ.cap_pos_iff
#print axioms RunGameZ.cap_recurrence
#print axioms RunGameZ.cap_anti_left
#print axioms RunGameZ.cap_anti_right
#print axioms RunGameZ.cap_anti
#print axioms RunGameZ.labelLt_irrefl
#print axioms RunGameZ.labelLt_trans
#print axioms RunGameZ.labelLt_total
#print axioms RunGameZ.labelLt_ne
#print axioms RunGameZ.SortedKeys.nodup
#print axioms RunGameZ.lookupBlock_eq_some_iff_mem
#print axioms RunGameZ.lookupBlock_eq_none_iff
#print axioms RunGameZ.insertBlockGo_keys_mem
#print axioms RunGameZ.insertBlockGo_sorted
#print axioms RunGameZ.insertBlock_sorted
#print axioms RunGameZ.lookupBlock_insertBlockGo_ne
#print axioms RunGameZ.lookupBlock_insertBlockGo_self
#print axioms RunGameZ.stepBlock_sorted
#print axioms RunGameZ.exists_min_of_bddBelow
#print axioms RunGameZ.exists_max_of_bddAbove
#print axioms RunGameZ.exists_kth_smallest_of_highInf
#print axioms RunGameZ.exists_kth_largest_of_lowInf
#print axioms RunGameZ.finite_split_card
#print axioms RunGameZ.exists_ith_of_finite
#print axioms RunGameZ.SizeMatches.weaken
#print axioms RunGameZ.finite_bddAbove_of_nonempty
#print axioms RunGameZ.finite_bddBelow_of_nonempty
#print axioms RunGameZ.SizeMatches.union
#print axioms RunGameZ.sizeMatches_cap_fin
#print axioms RunGameZ.SizeMatches.split_of_mem
#print axioms RunGameZ.SizeMatches.exists_split
#print axioms RunGameZ.matches_stepBlock
#print axioms RunGameZ.matches_append_forward
#print axioms RunGameZ.matches_append_backward
#print axioms RunGameZ.BinTree.all_get?
#print axioms RunGameZ.blockCert_sound
#print axioms RunGameZ.matches_nil_int
#print axioms RunGameZ.matches_nil_nat
-- Concrete Z and N winning-strategy certificates (CertZ.lean, CertN.lean)
#print axioms RunGameZ.certZ_5_4_valid
#print axioms RunGameZ.misere_5_4_Z_second_wins
#print axioms RunGameZ.not_misere_5_4_Z_first_wins
#print axioms RunGameZ.normal_6_5_Z_second_wins
#print axioms RunGameZ.not_normal_6_5_Z_first_wins
#print axioms RunGameZ.certN_5_4_valid
#print axioms RunGameZ.misere_5_4_N_second_wins
#print axioms RunGameZ.not_misere_5_4_N_first_wins
#print axioms RunGameZ.misere_6_4_N_first_wins
-- Main Refutation Theorems (Main.lean)
#print axioms RunGameZ.albert_et_al_2009_refuted
#print axioms RunGameZ.albert_et_al_2009_refuted_full
#print axioms RunGameZ.misere_5_4_and_6_4_N_contrast

-- CertFiniteDecks.lean (6 decls)
#print axioms RunGameZ.certFin_5_4_valid
#print axioms RunGameZ.openFin_5_4_valid
#print axioms RunGameZ.misere_5_4_fin_ge_34
#print axioms RunGameZ.certFin_6_4_valid
#print axioms RunGameZ.openFin_6_4_valid
#print axioms RunGameZ.misere_6_4_fin_ge_55
-- CertGridD3.lean (50 decls)
#print axioms RunGameZ.certMN_3_3_valid
#print axioms RunGameZ.openMN_3_3_valid
#print axioms RunGameZ.misere_3_3_N_first_wins
#print axioms RunGameZ.certMZ_4_3_valid
#print axioms RunGameZ.openMZ_4_3_valid
#print axioms RunGameZ.misere_4_3_Z_first_wins
#print axioms RunGameZ.certMN_4_3_valid
#print axioms RunGameZ.openMN_4_3_valid
#print axioms RunGameZ.misere_4_3_N_first_wins
#print axioms RunGameZ.certMZ_5_3_valid
#print axioms RunGameZ.openMZ_5_3_valid
#print axioms RunGameZ.misere_5_3_Z_first_wins
#print axioms RunGameZ.certMN_5_3_valid
#print axioms RunGameZ.openMN_5_3_valid
#print axioms RunGameZ.misere_5_3_N_first_wins
#print axioms RunGameZ.certMZ_6_3_valid
#print axioms RunGameZ.openMZ_6_3_valid
#print axioms RunGameZ.misere_6_3_Z_first_wins
#print axioms RunGameZ.certMN_6_3_valid
#print axioms RunGameZ.openMN_6_3_valid
#print axioms RunGameZ.misere_6_3_N_first_wins
#print axioms RunGameZ.certMZ_7_3_valid
#print axioms RunGameZ.openMZ_7_3_valid
#print axioms RunGameZ.misere_7_3_Z_first_wins
#print axioms RunGameZ.certMN_7_3_valid
#print axioms RunGameZ.openMN_7_3_valid
#print axioms RunGameZ.misere_7_3_N_first_wins
#print axioms RunGameZ.certMZ_8_3_valid
#print axioms RunGameZ.openMZ_8_3_valid
#print axioms RunGameZ.misere_8_3_Z_first_wins
#print axioms RunGameZ.certMN_8_3_valid
#print axioms RunGameZ.openMN_8_3_valid
#print axioms RunGameZ.misere_8_3_N_first_wins
#print axioms RunGameZ.certMZ_9_3_valid
#print axioms RunGameZ.openMZ_9_3_valid
#print axioms RunGameZ.misere_9_3_Z_first_wins
#print axioms RunGameZ.certMN_9_3_valid
#print axioms RunGameZ.openMN_9_3_valid
#print axioms RunGameZ.misere_9_3_N_first_wins
#print axioms RunGameZ.certMZ_10_3_valid
#print axioms RunGameZ.openMZ_10_3_valid
#print axioms RunGameZ.misere_10_3_Z_first_wins
#print axioms RunGameZ.certMN_10_3_valid
#print axioms RunGameZ.openMN_10_3_valid
#print axioms RunGameZ.misere_10_3_N_first_wins
#print axioms RunGameZ.normal_4_4_Z_first_wins
#print axioms RunGameZ.normal_5_4_Z_first_wins
#print axioms RunGameZ.normal_6_4_Z_first_wins
#print axioms RunGameZ.normal_7_4_Z_first_wins
#print axioms RunGameZ.normal_8_4_Z_first_wins
-- CertGridNormD3N.lean (12 decls)
#print axioms RunGameZ.certHN_3_3_valid
#print axioms RunGameZ.openHN_3_3_valid
#print axioms RunGameZ.normal_3_3_N_first_wins
#print axioms RunGameZ.certHN_4_3_valid
#print axioms RunGameZ.normal_4_3_N_second_wins
#print axioms RunGameZ.certHN_6_3_valid
#print axioms RunGameZ.normal_6_3_N_second_wins
#print axioms RunGameZ.certHN_8_3_valid
#print axioms RunGameZ.normal_8_3_N_second_wins
#print axioms RunGameZ.normal_5_3_N_first_wins
#print axioms RunGameZ.normal_7_3_N_first_wins
#print axioms RunGameZ.normal_9_3_N_first_wins
-- CertGridSmallD4D5.lean (19 decls)
#print axioms RunGameZ.certMZ_4_4_valid
#print axioms RunGameZ.openMZ_4_4_valid
#print axioms RunGameZ.misere_4_4_Z_first_wins
#print axioms RunGameZ.certMN_4_4_valid
#print axioms RunGameZ.openMN_4_4_valid
#print axioms RunGameZ.misere_4_4_N_first_wins
#print axioms RunGameZ.normal_5_5_Z_first_wins
#print axioms RunGameZ.certHN_4_4_valid
#print axioms RunGameZ.openHN_4_4_valid
#print axioms RunGameZ.normal_4_4_N_first_wins
#print axioms RunGameZ.certHN_5_4_valid
#print axioms RunGameZ.openHN_5_4_valid
#print axioms RunGameZ.normal_5_4_N_first_wins
#print axioms RunGameZ.certHN_6_4_valid
#print axioms RunGameZ.openHN_6_4_valid
#print axioms RunGameZ.normal_6_4_N_first_wins
#print axioms RunGameZ.certHN_5_5_valid
#print axioms RunGameZ.openHN_5_5_valid
#print axioms RunGameZ.normal_5_5_N_first_wins
-- CertMisere55N.lean (3 decls)
#print axioms RunGameZ.pM55N_valid
#print axioms RunGameZ.pM55N_open_valid
#print axioms RunGameZ.misere_5_5_N_first_wins
-- CertMisere55NShard0.lean (1 decls)
#print axioms RunGameZ.pM55NShard0_valid
-- CertMisere55NShard1.lean (1 decls)
#print axioms RunGameZ.pM55NShard1_valid
-- CertMisere55Z.lean (3 decls)
#print axioms RunGameZ.pM55Z_valid
#print axioms RunGameZ.pM55Z_open_valid
#print axioms RunGameZ.misere_5_5_Z_first_wins
-- CertMisere55ZShard0.lean (1 decls)
#print axioms RunGameZ.pM55ZShard0_valid
-- CertMisere55ZShard1.lean (1 decls)
#print axioms RunGameZ.pM55ZShard1_valid
-- CertMisere64Z.lean (9 decls)
#print axioms RunGameZ.certQ_6_4_valid
#print axioms RunGameZ.misere_6_4_Q_first_wins
#print axioms RunGameZ.normal_7_5_Q_first_wins
#print axioms RunGameZ.certZ_6_4_valid
#print axioms RunGameZ.misere_6_4_Z_second_wins
#print axioms RunGameZ.not_misere_6_4_Z_first_wins
#print axioms RunGameZ.normal_7_5_Z_second_wins
#print axioms RunGameZ.not_normal_7_5_Z_first_wins
#print axioms RunGameZ.thm_misere64_complete
-- CertMisere74N.lean (3 decls)
#print axioms RunGameZ.pM74N_valid
#print axioms RunGameZ.pM74N_open_valid
#print axioms RunGameZ.misere_7_4_N_first_wins
-- CertMisere74NShard0.lean (1 decls)
#print axioms RunGameZ.pM74NShard0_valid
-- CertMisere74NShard1.lean (1 decls)
#print axioms RunGameZ.pM74NShard1_valid
-- CertMisere74NShard10.lean (1 decls)
#print axioms RunGameZ.pM74NShard10_valid
-- CertMisere74NShard11.lean (1 decls)
#print axioms RunGameZ.pM74NShard11_valid
-- CertMisere74NShard12.lean (1 decls)
#print axioms RunGameZ.pM74NShard12_valid
-- CertMisere74NShard13.lean (1 decls)
#print axioms RunGameZ.pM74NShard13_valid
-- CertMisere74NShard14.lean (1 decls)
#print axioms RunGameZ.pM74NShard14_valid
-- CertMisere74NShard15.lean (1 decls)
#print axioms RunGameZ.pM74NShard15_valid
-- CertMisere74NShard2.lean (1 decls)
#print axioms RunGameZ.pM74NShard2_valid
-- CertMisere74NShard3.lean (1 decls)
#print axioms RunGameZ.pM74NShard3_valid
-- CertMisere74NShard4.lean (1 decls)
#print axioms RunGameZ.pM74NShard4_valid
-- CertMisere74NShard5.lean (1 decls)
#print axioms RunGameZ.pM74NShard5_valid
-- CertMisere74NShard6.lean (1 decls)
#print axioms RunGameZ.pM74NShard6_valid
-- CertMisere74NShard7.lean (1 decls)
#print axioms RunGameZ.pM74NShard7_valid
-- CertMisere74NShard8.lean (1 decls)
#print axioms RunGameZ.pM74NShard8_valid
-- CertMisere74NShard9.lean (1 decls)
#print axioms RunGameZ.pM74NShard9_valid
-- CertMisere74Z.lean (3 decls)
#print axioms RunGameZ.pM74Z_valid
#print axioms RunGameZ.pM74Z_open_valid
#print axioms RunGameZ.misere_7_4_Z_first_wins
-- CertMisere74ZShard0.lean (1 decls)
#print axioms RunGameZ.pM74ZShard0_valid
-- CertMisere74ZShard1.lean (1 decls)
#print axioms RunGameZ.pM74ZShard1_valid
-- CertMisere74ZShard2.lean (1 decls)
#print axioms RunGameZ.pM74ZShard2_valid
-- CertMisere74ZShard3.lean (1 decls)
#print axioms RunGameZ.pM74ZShard3_valid
-- CertMisere74ZShard4.lean (1 decls)
#print axioms RunGameZ.pM74ZShard4_valid
-- CertMisere74ZShard5.lean (1 decls)
#print axioms RunGameZ.pM74ZShard5_valid
-- CertMisere74ZShard6.lean (1 decls)
#print axioms RunGameZ.pM74ZShard6_valid
-- CertMisere74ZShard7.lean (1 decls)
#print axioms RunGameZ.pM74ZShard7_valid
-- CertMisere84Z.lean (4 decls)
#print axioms RunGameZ.pM84Z_valid
#print axioms RunGameZ.pM84Z_open_valid
#print axioms RunGameZ.misere_8_4_Z_first_wins
#print axioms RunGameZ.misere_8_4_Z_no_winning_reply
-- CertMisere84ZShard0.lean (1 decls)
#print axioms RunGameZ.pM84ZShard0_valid
-- CertMisere84ZShard1.lean (1 decls)
#print axioms RunGameZ.pM84ZShard1_valid
-- CertMisere84ZShard10.lean (1 decls)
#print axioms RunGameZ.pM84ZShard10_valid
-- CertMisere84ZShard11.lean (1 decls)
#print axioms RunGameZ.pM84ZShard11_valid
-- CertMisere84ZShard12.lean (1 decls)
#print axioms RunGameZ.pM84ZShard12_valid
-- CertMisere84ZShard13.lean (1 decls)
#print axioms RunGameZ.pM84ZShard13_valid
-- CertMisere84ZShard14.lean (1 decls)
#print axioms RunGameZ.pM84ZShard14_valid
-- CertMisere84ZShard15.lean (1 decls)
#print axioms RunGameZ.pM84ZShard15_valid
-- CertMisere84ZShard2.lean (1 decls)
#print axioms RunGameZ.pM84ZShard2_valid
-- CertMisere84ZShard3.lean (1 decls)
#print axioms RunGameZ.pM84ZShard3_valid
-- CertMisere84ZShard4.lean (1 decls)
#print axioms RunGameZ.pM84ZShard4_valid
-- CertMisere84ZShard5.lean (1 decls)
#print axioms RunGameZ.pM84ZShard5_valid
-- CertMisere84ZShard6.lean (1 decls)
#print axioms RunGameZ.pM84ZShard6_valid
-- CertMisere84ZShard7.lean (1 decls)
#print axioms RunGameZ.pM84ZShard7_valid
-- CertMisere84ZShard8.lean (1 decls)
#print axioms RunGameZ.pM84ZShard8_valid
-- CertMisere84ZShard9.lean (1 decls)
#print axioms RunGameZ.pM84ZShard9_valid
-- CertNormal103N.lean (2 decls)
#print axioms RunGameZ.pN103_valid
#print axioms RunGameZ.normal_10_3_N_second_wins
-- CertNormal103NShard0.lean (1 decls)
#print axioms RunGameZ.pN103Shard0_valid
-- CertNormal103NShard1.lean (1 decls)
#print axioms RunGameZ.pN103Shard1_valid
-- CertNormal103NShard2.lean (1 decls)
#print axioms RunGameZ.pN103Shard2_valid
-- CertNormal103NShard3.lean (1 decls)
#print axioms RunGameZ.pN103Shard3_valid
-- CertNormal65N.lean (6 decls)
#print axioms RunGameZ.p65N_valid
#print axioms RunGameZ.normal_6_5_N_second_wins
#print axioms RunGameZ.not_normal_6_5_N_first_wins
#print axioms RunGameZ.thm_normal65_complete
#print axioms RunGameZ.normal_7_5_N_first_wins
#print axioms RunGameZ.prop_normal75_complete
-- CertNormal65NShard0.lean (1 decls)
#print axioms RunGameZ.p65NShard0_valid
-- CertNormal65NShard1.lean (1 decls)
#print axioms RunGameZ.p65NShard1_valid
-- CertNormal65NShard2.lean (1 decls)
#print axioms RunGameZ.p65NShard2_valid
-- CertNormal65NShard3.lean (1 decls)
#print axioms RunGameZ.p65NShard3_valid
-- CertNormal74N.lean (3 decls)
#print axioms RunGameZ.pN74_valid
#print axioms RunGameZ.pN74_open_valid
#print axioms RunGameZ.normal_7_4_N_first_wins
-- CertNormal74NShard0.lean (1 decls)
#print axioms RunGameZ.pN74Shard0_valid
-- CertNormal74NShard1.lean (1 decls)
#print axioms RunGameZ.pN74Shard1_valid
-- CertNormal84N.lean (3 decls)
#print axioms RunGameZ.pN84_valid
#print axioms RunGameZ.pN84_open_valid
#print axioms RunGameZ.normal_8_4_N_first_wins
-- CertNormal84NShard0.lean (1 decls)
#print axioms RunGameZ.pN84Shard0_valid
-- CertNormal84NShard1.lean (1 decls)
#print axioms RunGameZ.pN84Shard1_valid
-- CertNormal84NShard2.lean (1 decls)
#print axioms RunGameZ.pN84Shard2_valid
-- CertNormal84NShard3.lean (1 decls)
#print axioms RunGameZ.pN84Shard3_valid
-- CertQGrid.lean (54 decls)
#print axioms RunGameZ.certQ_3_3_valid
#print axioms RunGameZ.misere_3_3_Q_first_wins
#print axioms RunGameZ.certQ_4_3_valid
#print axioms RunGameZ.misere_4_3_Q_first_wins
#print axioms RunGameZ.certQ_5_3_valid
#print axioms RunGameZ.misere_5_3_Q_first_wins
#print axioms RunGameZ.certQ_6_3_valid
#print axioms RunGameZ.misere_6_3_Q_first_wins
#print axioms RunGameZ.certQ_7_3_valid
#print axioms RunGameZ.misere_7_3_Q_first_wins
#print axioms RunGameZ.certQ_8_3_valid
#print axioms RunGameZ.misere_8_3_Q_first_wins
#print axioms RunGameZ.certQ_9_3_valid
#print axioms RunGameZ.misere_9_3_Q_first_wins
#print axioms RunGameZ.certQ_10_3_valid
#print axioms RunGameZ.misere_10_3_Q_first_wins
#print axioms RunGameZ.certQ_4_4_valid
#print axioms RunGameZ.misere_4_4_Q_first_wins
#print axioms RunGameZ.certQ_7_4_valid
#print axioms RunGameZ.misere_7_4_Q_first_wins
#print axioms RunGameZ.certQ_8_4_valid
#print axioms RunGameZ.misere_8_4_Q_first_wins
#print axioms RunGameZ.certQ_9_4_valid
#print axioms RunGameZ.misere_9_4_Q_first_wins
#print axioms RunGameZ.certQ_10_4_valid
#print axioms RunGameZ.misere_10_4_Q_first_wins
#print axioms RunGameZ.certQ_11_4_valid
#print axioms RunGameZ.misere_11_4_Q_first_wins
#print axioms RunGameZ.certQ_5_5_valid
#print axioms RunGameZ.misere_5_5_Q_first_wins
#print axioms RunGameZ.certQ_6_5_valid
#print axioms RunGameZ.misere_6_5_Q_first_wins
#print axioms RunGameZ.normal_4_4_Q_first_wins
#print axioms RunGameZ.normal_5_4_Q_first_wins
#print axioms RunGameZ.normal_6_4_Q_first_wins
#print axioms RunGameZ.normal_7_4_Q_first_wins
#print axioms RunGameZ.normal_8_4_Q_first_wins
#print axioms RunGameZ.normal_5_5_Q_first_wins
#print axioms RunGameZ.normal_3_3_Q_first_wins
#print axioms RunGameZ.normal_3_3_Z_first_wins
#print axioms RunGameZ.normal_4_3_Q_second_wins
#print axioms RunGameZ.normal_4_3_Z_second_wins
#print axioms RunGameZ.normal_5_3_Q_first_wins
#print axioms RunGameZ.normal_5_3_Z_first_wins
#print axioms RunGameZ.normal_6_3_Q_second_wins
#print axioms RunGameZ.normal_6_3_Z_second_wins
#print axioms RunGameZ.normal_7_3_Q_first_wins
#print axioms RunGameZ.normal_7_3_Z_first_wins
#print axioms RunGameZ.normal_8_3_Q_second_wins
#print axioms RunGameZ.normal_8_3_Z_second_wins
#print axioms RunGameZ.normal_9_3_Q_first_wins
#print axioms RunGameZ.normal_9_3_Z_first_wins
#print axioms RunGameZ.normal_10_3_Q_second_wins
#print axioms RunGameZ.normal_10_3_Z_second_wins
-- CertSecondMoves54.lean (16 decls)
#print axioms RunGameZ.misere_4_4_Z_no_winning_reply
#print axioms RunGameZ.certSM54_valid
#print axioms RunGameZ.openSM54_neg_4
#print axioms RunGameZ.openSM54_neg_5
#print axioms RunGameZ.openSM54_neg_6
#print axioms RunGameZ.openSM54_neg_7
#print axioms RunGameZ.openSM54_neg_8
#print axioms RunGameZ.openSM54_neg_9
#print axioms RunGameZ.openSM54_pos_3
#print axioms RunGameZ.openSM54_pos_4
#print axioms RunGameZ.openSM54_pos_5
#print axioms RunGameZ.openSM54_pos_6
#print axioms RunGameZ.openSM54_pos_7
#print axioms RunGameZ.openSM54_pos_8
#print axioms RunGameZ.openSM54_pos_9
#print axioms RunGameZ.misere_5_4_Z_winning_replies
-- CertSecondMoves64.lean (13 decls)
#print axioms RunGameZ.pSM64_valid
#print axioms RunGameZ.misere_7_4_Z_no_winning_reply
#print axioms RunGameZ.openSM64_neg_0
#print axioms RunGameZ.openSM64_pos_0
#print axioms RunGameZ.openSM64_neg_1
#print axioms RunGameZ.openSM64_pos_1
#print axioms RunGameZ.openSM64_neg_2
#print axioms RunGameZ.openSM64_pos_2
#print axioms RunGameZ.openSM64_neg_3
#print axioms RunGameZ.openSM64_pos_3
#print axioms RunGameZ.openSM64_neg_4
#print axioms RunGameZ.openSM64_pos_4
#print axioms RunGameZ.misere_6_4_Z_winning_replies
-- CertSecondMoves64Shard0.lean (1 decls)
#print axioms RunGameZ.pSM64Shard0_valid
-- CertSecondMoves64Shard1.lean (1 decls)
#print axioms RunGameZ.pSM64Shard1_valid
-- CertSecondMoves64Shard2.lean (1 decls)
#print axioms RunGameZ.pSM64Shard2_valid
-- CertSecondMoves64Shard3.lean (1 decls)
#print axioms RunGameZ.pSM64Shard3_valid
-- MaxLean.lean (8 decls)
#print axioms RunGameZ.all_4_headline_theorems_complete
#print axioms RunGameZ.prop_grid_misere_d3_complete
#print axioms RunGameZ.prop_grid_normal_d3_complete
#print axioms RunGameZ.prop_grid_normal_d4_complete
#print axioms RunGameZ.prop_grid_normal_d5_complete
#print axioms RunGameZ.prop_grid_misere_d4_d5_proved
#print axioms RunGameZ.prop_second_moves_Z_4_to_8
#print axioms RunGameZ.prop_finite_decks_misere_54_64
-- MaxLeanKernel.lean (29 decls)
#print axioms RunGameZ.normal_shift_zero_cons
#print axioms RunGameZ.nat_normal_lift
#print axioms RunGameZ.misere_k_2_even_win
#print axioms RunGameZ.misere_k_2_odd_loss
#print axioms RunGameZ.normal_a_3_odd_win
#print axioms RunGameZ.normal_a_3_even_loss
#print axioms RunGameZ.hasIncRun_map_add
#print axioms RunGameZ.hasDecRun_map_add
#print axioms RunGameZ.isTerminal_map_add
#print axioms RunGameZ.misere_translate_int
#print axioms RunGameZ.misereWin_nil_iff_misereLoss_singleton_zero
#print axioms RunGameZ.misere_no_winning_reply_of_win
#print axioms RunGameZ.matches_two_int_neg
#print axioms RunGameZ.matches_two_int_pos
#print axioms RunGameZ.matches_nil_fin
#print axioms RunGameZ.matches_nil_fin_ge
#print axioms RunGameZ.mem_dedupList
#print axioms RunGameZ.checkPTreeMisere_get?
#print axioms RunGameZ.pOnlyMisere_sound
#print axioms RunGameZ.pOnlyMisere_loss
#print axioms RunGameZ.pOnlyMisere_win
#print axioms RunGameZ.checkPTreeHalfN_get?
#print axioms RunGameZ.matchesHalfN_not_terminal_step
#print axioms RunGameZ.matchesHalfN_forward
#print axioms RunGameZ.matchesHalfN_backward
#print axioms RunGameZ.pOnlyHalfN_sound
#print axioms RunGameZ.pOnlyHalfN_loss
#print axioms RunGameZ.pOnlyHalfN_win
#print axioms RunGameZ.matchesHalfN_nil_nat
-- ShardHelpers.lean (5 decls)
#print axioms RunGameZ.checkPTreeMisere_node2
#print axioms RunGameZ.checkPTreeMisere_node4
#print axioms RunGameZ.checkPTreeMisere_node8
#print axioms RunGameZ.checkPTreeHalfN_node2
#print axioms RunGameZ.checkPTreeHalfN_node4

-- PaperDraft2.lean (1 decl)
#print axioms RunGameZ.prop_grid_finite_lean_core

-- NormalBase1.lean (30 decls)
#print axioms RunGameZ.cap1_dead
#print axioms RunGameZ.cap1_eq_two_mul_cap_add_one
#print axioms RunGameZ.cap1_pos
#print axioms RunGameZ.cap1_recurrence
#print axioms RunGameZ.cap1_anti_left
#print axioms RunGameZ.cap1_anti_right
#print axioms RunGameZ.cap1_anti
#print axioms RunGameZ.cap1_ge_erdos_szekeres
#print axioms RunGameZ.cap1_6_5_zero_zero
#print axioms RunGameZ.exists_notMem_of_length_lt_card
#print axioms RunGameZ.normal_fintype_determinacy
#print axioms RunGameZ.normal_fin_determinacy
#print axioms RunGameZ.normal_fin_nil_determinacy
#print axioms RunGameZ.normalLoss_fin_iff_not_normalWin
#print axioms RunGameZ.Base1Equiv.symm
#print axioms RunGameZ.base1Contrib_subset_fiber
#print axioms RunGameZ.fiber_disjoint_ne
#print axioms RunGameZ.ncard_biUnion_finset_pairwise
#print axioms RunGameZ.finset_sum_min_eq
#print axioms RunGameZ.fiber_append_eq_biUnion
#print axioms RunGameZ.base1Equiv_step
#print axioms RunGameZ.base1Equiv_normal_iff
#print axioms RunGameZ.base1Equiv_nil_fin
#print axioms RunGameZ.normal_fin_ge_cap1_equiv
#print axioms RunGameZ.normal_fin_ge_cap1_iff
#print axioms RunGameZ.normal_6_5_fin_ge_251_iff
#print axioms RunGameZ.base1Equiv_of_matchesBase1
#print axioms RunGameZ.matchesBase1_normal_iff
#print axioms RunGameZ.matchesBase1_nil_fin
#print axioms RunGameZ.matchesBase1_nil_fin_ge

-- SharpFinKernel.lean (38 decls)
#print axioms RunGameZ.capSF_dead
#print axioms RunGameZ.capSF_corner
#print axioms RunGameZ.capSF_edge_left
#print axioms RunGameZ.capSF_edge_right
#print axioms RunGameZ.capSF_recurrence_interior
#print axioms RunGameZ.capSF_pos_iff
#print axioms RunGameZ.capSF_recurrence
#print axioms RunGameZ.capSF_anti_left
#print axioms RunGameZ.capSF_anti_right
#print axioms RunGameZ.capSF_anti
#print axioms RunGameZ.capSF_6_5_zero_zero
#print axioms RunGameZ.SortedSF.nodup
#print axioms RunGameZ.lookupSF_eq_of_mem
#print axioms RunGameZ.lookupSF_eq_zero_of_notMem
#print axioms RunGameZ.mem_of_lookupSF_pos
#print axioms RunGameZ.insertSFGo_keys_mem
#print axioms RunGameZ.insertSFGo_sorted
#print axioms RunGameZ.insertSF_sorted
#print axioms RunGameZ.insertSF_bounds
#print axioms RunGameZ.lookupSF_insertSFGo_ne
#print axioms RunGameZ.lookupSF_insertSFGo_self
#print axioms RunGameZ.lookupSF_insertSF
#print axioms RunGameZ.stepSF_sorted
#print axioms RunGameZ.stepSF_bounds
#print axioms RunGameZ.mem_allSFMoves
#print axioms RunGameZ.checkPTreeSF_node2
#print axioms RunGameZ.checkPTreeSF_node4
#print axioms RunGameZ.checkPTreeSF_get?
#print axioms RunGameZ.matchesSharpFin_not_terminal_step
#print axioms RunGameZ.matchesSharpFin_exists_second_unused
#print axioms RunGameZ.matchesSharpFin_stepSF
#print axioms RunGameZ.matchesSharpFin_forward
#print axioms RunGameZ.matchesSharpFin_backward
#print axioms RunGameZ.pOnlySF_sound
#print axioms RunGameZ.pOnlySF_loss
#print axioms RunGameZ.pOnlySF_win
#print axioms RunGameZ.matchesSharpFin_nil_fin
#print axioms RunGameZ.matchesSharpFin_nil_fin_ge

-- CertNormal65FinShard0..3.lean (4 decls)
#print axioms RunGameZ.p65FinShard0_valid
#print axioms RunGameZ.p65FinShard1_valid
#print axioms RunGameZ.p65FinShard2_valid
#print axioms RunGameZ.p65FinShard3_valid

-- CertNormal65Fin.lean (5 decls)
#print axioms RunGameZ.p65Fin_valid
#print axioms RunGameZ.openFin_normal_6_5_valid
#print axioms RunGameZ.normal_6_5_fin_ge_90
#print axioms RunGameZ.normal_6_5_fin_ge_251
#print axioms RunGameZ.prop_finite_decks_complete
