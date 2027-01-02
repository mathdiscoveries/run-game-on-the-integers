/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RunGameZ.MaxLeanKernel

/-!
# Binary-Tree Shard Assembly Lemmas for `RunGameZ`

Combines 2-way, 4-way and 8-way `BinTree` shards, separately kernel-checked against the shared
`rootTable`, in `O(1)` kernel steps without unfolding that table.
-/

@[expose] public section

namespace RunGameZ

theorem checkPTreeMisere_node2 {a d : ℕ} {rt pL pR : BinTree BlockPos}
    {wL wR : BinTree (List ℕ)} {p0 : BlockPos} {w0 : List ℕ}
    (h0 : checkPNodeMisere a d rt p0 w0 = true)
    (hL : checkPTreeMisere a d rt pL wL = true)
    (hR : checkPTreeMisere a d rt pR wR = true) :
    checkPTreeMisere a d rt (.node p0 pL pR) (.node w0 wL wR) = true := by
  simp [checkPTreeMisere, h0, hL, hR]

theorem checkPTreeMisere_node4 {a d : ℕ} {rt pLL pLR pRL pRR : BinTree BlockPos}
    {wLL wLR wRL wRR : BinTree (List ℕ)} {p0 p1 p2 : BlockPos} {w0 w1 w2 : List ℕ}
    (h0 : checkPNodeMisere a d rt p0 w0 = true)
    (h1 : checkPNodeMisere a d rt p1 w1 = true)
    (h2 : checkPNodeMisere a d rt p2 w2 = true)
    (hLL : checkPTreeMisere a d rt pLL wLL = true)
    (hLR : checkPTreeMisere a d rt pLR wLR = true)
    (hRL : checkPTreeMisere a d rt pRL wRL = true)
    (hRR : checkPTreeMisere a d rt pRR wRR = true) :
    checkPTreeMisere a d rt
      (.node p0 (.node p1 pLL pLR) (.node p2 pRL pRR))
      (.node w0 (.node w1 wLL wLR) (.node w2 wRL wRR)) = true := by
  simp [checkPTreeMisere, h0, h1, h2, hLL, hLR, hRL, hRR]

theorem checkPTreeMisere_node8 {a d : ℕ}
    {rt p00 p01 p02 p03 p04 p05 p06 p07 : BinTree BlockPos}
    {w00 w01 w02 w03 w04 w05 w06 w07 : BinTree (List ℕ)}
    {p0 p1 p2 p3 p4 p5 p6 : BlockPos} {w0 w1 w2 w3 w4 w5 w6 : List ℕ}
    (h0 : checkPNodeMisere a d rt p0 w0 = true)
    (h1 : checkPNodeMisere a d rt p1 w1 = true)
    (h2 : checkPNodeMisere a d rt p2 w2 = true)
    (h3 : checkPNodeMisere a d rt p3 w3 = true)
    (h4 : checkPNodeMisere a d rt p4 w4 = true)
    (h5 : checkPNodeMisere a d rt p5 w5 = true)
    (h6 : checkPNodeMisere a d rt p6 w6 = true)
    (hs0 : checkPTreeMisere a d rt p00 w00 = true)
    (hs1 : checkPTreeMisere a d rt p01 w01 = true)
    (hs2 : checkPTreeMisere a d rt p02 w02 = true)
    (hs3 : checkPTreeMisere a d rt p03 w03 = true)
    (hs4 : checkPTreeMisere a d rt p04 w04 = true)
    (hs5 : checkPTreeMisere a d rt p05 w05 = true)
    (hs6 : checkPTreeMisere a d rt p06 w06 = true)
    (hs7 : checkPTreeMisere a d rt p07 w07 = true) :
    checkPTreeMisere a d rt
      (.node p0
        (.node p1 (.node p3 p00 p01) (.node p5 p02 p03))
        (.node p2 (.node p4 p04 p05) (.node p6 p06 p07)))
      (.node w0
        (.node w1 (.node w3 w00 w01) (.node w5 w02 w03))
        (.node w2 (.node w4 w04 w05) (.node w6 w06 w07))) = true := by
  simp [checkPTreeMisere, h0, h1, h2, h3, h4, h5, h6, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]

theorem checkPTreeHalfN_node2 {a d : ℕ} {rt pL pR : BinTree BlockPos}
    {wL wR : BinTree (List ℕ)} {p0 : BlockPos} {w0 : List ℕ}
    (h0 : checkPNodeHalfN a d rt p0 w0 = true)
    (hL : checkPTreeHalfN a d rt pL wL = true)
    (hR : checkPTreeHalfN a d rt pR wR = true) :
    checkPTreeHalfN a d rt (.node p0 pL pR) (.node w0 wL wR) = true := by
  simp [checkPTreeHalfN, h0, hL, hR]

theorem checkPTreeHalfN_node4 {a d : ℕ} {rt pLL pLR pRL pRR : BinTree BlockPos}
    {wLL wLR wRL wRR : BinTree (List ℕ)} {p0 p1 p2 : BlockPos} {w0 w1 w2 : List ℕ}
    (h0 : checkPNodeHalfN a d rt p0 w0 = true)
    (h1 : checkPNodeHalfN a d rt p1 w1 = true)
    (h2 : checkPNodeHalfN a d rt p2 w2 = true)
    (hLL : checkPTreeHalfN a d rt pLL wLL = true)
    (hLR : checkPTreeHalfN a d rt pLR wLR = true)
    (hRL : checkPTreeHalfN a d rt pRL wRL = true)
    (hRR : checkPTreeHalfN a d rt pRR wRR = true) :
    checkPTreeHalfN a d rt
      (.node p0 (.node p1 pLL pLR) (.node p2 pRL pRR))
      (.node w0 (.node w1 wLL wLR) (.node w2 wRL wRR)) = true := by
  simp [checkPTreeHalfN, h0, h1, h2, hLL, hLR, hRL, hRR]

end RunGameZ
