/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated
public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Examples

/-! # Correlation matters even for a two-stage actual program

Two complementary store guards are executed twice. Independent choices
have optimal worst-test acceptance one eighth (the test states each have
trace one half); choosing the same guard in both periods gives one quarter
on both tests. This doubles the guaranteed success without observing the
store. Both bounds are exact.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning HorizonPruning.Correlated
open PruningTransport.Examples HorizonPruning.Randomized.Examples
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.Correlated.Examples

/-- The two-stage retained path with its two guard choices fixed. -/
def pairPath (u : Fin 2 × Fin 2) : ChoicePath [guardedStage, guardedStage] :=
  .cons u.1 (.cons u.2 .nil)

theorem pair_wp_top (a b : Fin 2) :
    sequenceWP (pairPath (a,b)).programs (⊤ : CQAssertion (Store Unit) 1) =
      if a = b then storeMenu a else ⊥ := by
  funext σ
  change wp (guardAction a) (wp (guardAction b) ⊤) σ = _
  rw [guard_wp, guard_wp]
  by_cases h : a = b
  · subst b
    by_cases h' : a = storeAction σ <;> simp [storeMenu, h']
  · by_cases ha : a = storeAction σ
    · have hb : b ≠ storeAction σ := fun hb ↦ h (ha.trans hb.symm)
      simp [h, ha, hb]
    · simp [h, ha]

/-- Each path passes a test input exactly when both guard choices match
that input's recorded store. -/
theorem pair_score (u : Fin 2 × Fin 2) (j : Fin 2) :
    expect (branchAt j) (sequenceWP (pairPath u).programs ⊤) =
      if u.1 = j ∧ u.2 = j then 1/2 else 0 := by
  rcases u with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    norm_num [pair_wp_top, branchAt_score, expect_bot]

theorem original_accept (j : Fin 2) :
    expect (branchAt j) (sequenceWP ([guardedStage, guardedStage].map Stage.original) ⊤) =
      1/2 := by
  change expect (branchAt j) (wp .skip (wp .skip ⊤)) = _
  norm_num [wp_skip, expect_top, branchAt_trace]

/-- Acceptance of one arbitrary joint probability law on complete paths. -/
noncomputable def lawScore (w : Fin 2 × Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  ∑ u, w u * expect (branchAt j) (sequenceWP (pairPath u).programs ⊤)

theorem product_score (p q : Fin 2 → ℝ) (j : Fin 2) :
    lawScore (fun u ↦ p u.1 * q u.2) j = p j * q j / 2 := by
  unfold lawScore
  rw [Fintype.sum_prod_type]
  fin_cases j <;> norm_num [Fin.sum_univ_two, pair_score] <;> ring

/-- Every independent two-stage law has some input test with score at
most one eighth. The two stage probabilities need not be identical. -/
theorem independent_upper (p q : Fin 2 → ℝ) (hp : p ∈ weights (Fin 2))
    (hq : q ∈ weights (Fin 2)) :
    ∃ j, lawScore (fun u ↦ p u.1 * q u.2) j ≤ 1/8 := by
  have hp' : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have hq' : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  have hbound (j : Fin 2) (h : p j + q j ≤ 1) : p j * q j / 2 ≤ 1/8 := by
    have hm := mul_nonneg (sub_nonneg.mpr h) (by linarith [hp.1 j, hq.1 j] :
      0 ≤ 1 + (p j + q j))
    nlinarith [sq_nonneg (p j - q j)]
  by_cases h : p 0 + q 0 ≤ 1
  · exact ⟨0, by rw [product_score]; exact hbound 0 h⟩
  · exact ⟨1, by rw [product_score]; exact hbound 1 (by linarith)⟩

/-- The independent fair product attains the one-eighth bound at both tests. -/
theorem fair_product (j : Fin 2) :
    lawScore (fun u : Fin 2 × Fin 2 ↦ (1/2 : ℝ) * (1/2 : ℝ)) j = 1/8 := by
  change lawScore (fun u : Fin 2 × Fin 2 ↦ (fun _ : Fin 2 ↦ (1/2 : ℝ)) u.1 *
    (fun _ : Fin 2 ↦ (1/2 : ℝ)) u.2) j = _
  rw [product_score]
  norm_num

/-- Correlated choices: draw one fair guard and use it in both periods. -/
noncomputable def diagonalLaw (u : Fin 2 × Fin 2) : ℝ :=
  if u.1 = u.2 then 1/2 else 0

theorem diagonalLaw_weights : diagonalLaw ∈ weights (Fin 2 × Fin 2) := by
  refine ⟨fun u ↦ ?_, ?_⟩
  · unfold diagonalLaw
    split <;> norm_num
  · rw [Fintype.sum_prod_type]
    norm_num [diagonalLaw, Fin.sum_univ_two]

/-- One common correlated law doubles the worst-test acceptance of the
best independent law, without access to the actual input. -/
theorem diagonal_accept (j : Fin 2) : lawScore diagonalLaw j = 1/4 := by
  unfold lawScore
  rw [Fintype.sum_prod_type]
  fin_cases j <;> norm_num [diagonalLaw, Fin.sum_univ_two, pair_score]

/-- No correlated law can exceed a quarter on both half-mass input tests. -/
theorem correlated_upper (w : Fin 2 × Fin 2 → ℝ)
    (hw : w ∈ weights (Fin 2 × Fin 2)) : ∃ j, lawScore w j ≤ 1/4 := by
  have ht (u : Fin 2 × Fin 2) :
      expect (branchAt 0) (sequenceWP (pairPath u).programs ⊤) +
        expect (branchAt 1) (sequenceWP (pairPath u).programs ⊤) ≤ 1/2 := by
    rcases u with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> norm_num [pair_score]
  have hs : lawScore w 0 + lawScore w 1 ≤ 1/2 := by
    unfold lawScore
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ u, w u * (expect (branchAt 0) (sequenceWP (pairPath u).programs ⊤) +
          expect (branchAt 1) (sequenceWP (pairPath u).programs ⊤)) := by
        simp only [mul_add]
      _ ≤ ∑ u, w u * (1/2 : ℝ) := Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left (ht u) (hw.1 u)
      _ = _ := by rw [← Finset.sum_mul, hw.2]; norm_num
  by_cases h : lawScore w 0 ≤ 1/4
  · exact ⟨0,h⟩
  · exact ⟨1,by linarith⟩

theorem pathLoss_sum (w : Fin 2 × Fin 2 → ℝ) (hw : w ∈ weights (Fin 2 × Fin 2))
    (j : Fin 2) :
    ∑ u, w u * pathLoss pairPath branchAt ⊤ u j = 1/2 - lawScore w j := by
  simp only [pathLoss, original_accept, lawScore, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hw.2, one_mul]

/-- The attained finite-test duality accurately prices this actual
two-stage guarded program: a correlated law exists exactly at tolerance
one quarter or larger on the half-mass tests. -/
theorem correlated_guard_dual (δ : ℝ) :
    (∀ v : Fin 2 → ℝ, v ∈ weights (Fin 2) →
      ∃ u, ∑ j, v j * pathLoss pairPath branchAt ⊤ u j ≤ δ) ↔ 1/4 ≤ δ := by
  rw [← correlated_feasible_iff pairPath branchAt ⊤ δ]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨j, hj⟩ := correlated_upper w hw
    have hh := h j
    rw [pathLoss_sum w hw] at hh
    linarith
  · intro h
    refine ⟨diagonalLaw, diagonalLaw_weights, fun j ↦ ?_⟩
    rw [pathLoss_sum diagonalLaw diagonalLaw_weights, diagonal_accept]
    linarith

end HorizonPruning.Correlated.Examples
