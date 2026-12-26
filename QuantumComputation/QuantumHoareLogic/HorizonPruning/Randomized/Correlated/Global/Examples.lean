/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.Global
public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.GuardSeparation

/-! # Sharp global guard certificate and actual state mixtures -/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning HorizonPruning.Global
open PruningTransport.Examples HorizonPruning.Randomized.Examples
open HorizonPruning.Correlated.Examples
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.Global.Examples

/-- A genuine normalized state on one test store (rather than the
half-mass version used by the preceding finite-test controls). -/
noncomputable def fullInput (j : Fin 2) : CQState (Store Unit) 1 :=
  pointState (storeAt j) (PartialDensityOperator.single 0 1)

theorem fullInput_trace (j : Fin 2) : (fullInput j).trace = 1 := by
  simp [fullInput, trace_pointState, PartialDensityOperator.trace_single]

/-- The equal mixture of two actual preparations has normalized trace
and gives the same success probability to each complementary guard.
It is the actual CQ mixture, not a surrogate payoff vector. -/
theorem normalized_mixture_control :
    ∃ Δ : CQState (Store Unit) 1, Δ.trace = 1 ∧
      ∀ i : Fin 2, expect Δ (wp (guardAction i) ⊤) = 1/2 := by
  let v : Fin 2 → ℝ := fun _ ↦ 1/2
  have hv : v ∈ weights (Fin 2) := ⟨fun _ ↦ by norm_num [v], by norm_num [v, Fin.sum_univ_two]⟩
  refine ⟨mixInputs v hv fullInput fullInput_trace,
    mixInputs_trace v hv fullInput fullInput_trace, fun i ↦ ?_⟩
  have h (j i : Fin 2) : expect (fullInput j) (wp (guardAction i) ⊤) =
      if i = j then 1 else 0 := by
    rw [guard_wp_top, fullInput, expect_pointState]
    unfold storeMenu
    rw [storeAction_at]
    by_cases hij : i = j
    · simp [hij, score, PartialDensityOperator.single, HermitianMat.one_inner]
    · simp [hij, score]
  rw [mixInputs_expect]
  fin_cases i <;> norm_num [v, Fin.sum_univ_two, h]

/-- The same diagonal two-path law from the finite-test construction
dominates the actual original assertion at tolerance one half across
every store, including stores not listed in the finite-test example. -/
theorem diagonal_global_witness :
    StorewiseWitness (fun u ↦ sequenceWP (pairPath u).programs ⊤)
      (sequenceWP ([guardedStage,guardedStage].map Stage.original) ⊤) diagonalLaw (1/2) := by
  intro σ
  change (wp (.skip : QProg Unit 1) (wp .skip ⊤) σ).1 ≤ _
  rw [wp_skip, wp_skip]
  unfold mixture
  rw [Fintype.sum_prod_type]
  have hc : storeAction σ = 0 ∨ storeAction σ = 1 := by
    generalize storeAction σ = k
    fin_cases k <;> simp
  rcases hc with h | h <;>
    norm_num [Fin.sum_univ_two, diagonalLaw, pair_wp_top, storeMenu, h, ← add_smul]

/-- Exact threshold for covering every normalized actual CQ input in
the two-stage guard example. The common mixture exists at tolerance
one half; the earlier sharp half-mass tests exclude every smaller
tolerance. This consumes the new all-store completeness theorem. -/
theorem global_guard_threshold (δ : ℝ) :
    (∀ Δ : CQState (Store Unit) 1, Δ.trace = 1 →
      ∃ u, inputLoss pairPath (⊤ : CQAssertion (Store Unit) 1) Δ u ≤ δ) ↔ 1/2 ≤ δ := by
  rw [global_witness_iff pairPath ⊤ δ]
  constructor
  · rintro ⟨w, hw, hdom⟩
    obtain ⟨j, hj⟩ := correlated_upper w hw
    have h := weighted_loss (fun u ↦ sequenceWP (pairPath u).programs ⊤)
      (sequenceWP ([guardedStage,guardedStage].map Stage.original) ⊤)
      w hw.1 hw.2 δ hdom (branchAt j)
    rw [original_accept, branchAt_trace] at h
    change (1/2 : ℝ) ≤ lawScore w j + δ * ((1/2 : ℝ≥0) : ℝ) at h
    norm_num at h
    linarith
  · intro h
    refine ⟨diagonalLaw, diagonalLaw_weights, fun σ ↦ ?_⟩
    have hh := diagonal_global_witness σ
    apply hh.trans
    gcongr

end HorizonPruning.Global.Examples
