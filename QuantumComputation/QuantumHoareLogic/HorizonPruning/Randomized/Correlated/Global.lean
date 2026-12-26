/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated
public import QuantumComputation.QuantumHoareLogic.ResourceCounting.StateMixtures
public import Mathlib.Topology.Compactness.Compact

/-! # A global path witness across all classical stores

A finite menu of actual retained paths and one terminal assertion are
fixed. If every normalized CQ input admits a path within tolerance, one
common correlated law gives a storewise Loewner certificate. Finite
families of input tests reduce to the preceding simplex minimax theorem
because their mixtures are actual normalized CQ states. Compactness is
needed only for the finite path-weight simplex, not for the store space
or the space of CQ states. Point-state tests then recover operator order.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning HorizonPruning.Correlated
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.Global

section Mixtures

variable {State : Type*} {d : ℕ}

/-- Genuine pointwise nonnegative scaling of a CQ state by a factor at
most one, including exact trace rescaling. -/
noncomputable def scaleState (q : ℝ≥0) (hq : q ≤ 1) (Δ : CQState State d) :
    CQState State d := by
  let scaled (σ : State) : 𝒟 (Fin d) := ⟨(q : ℝ) • (Δ σ).1,
    smul_nonneg (NNReal.coe_nonneg q) (Δ σ).2.1, by
      rw [HermitianMat.trace_smul]
      have hqr : (q : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hq
      calc
        _ ≤ 1 * (Δ σ).1.trace :=
          mul_le_mul_of_nonneg_right hqr (NNReal.coe_nonneg (Δ σ).trace)
        _ ≤ 1 := by simpa using (Δ σ).2.2⟩
  have ht (σ : State) : (scaled σ).trace = q * (Δ σ).trace := by
    apply Subtype.ext
    exact HermitianMat.trace_smul _ _
  refine ⟨scaled, ⟨q * Δ.trace, ?_, ?_⟩⟩
  · simpa only [ht] using Δ.hasSum_trace.mul_left q
  · calc
      q * Δ.trace ≤ 1 * Δ.trace := mul_le_mul_of_nonneg_right hq zero_le
      _ ≤ 1 := by simpa using Δ.trace_le_one

theorem scaleState_apply (q : ℝ≥0) (hq : q ≤ 1) (Δ : CQState State d) (σ : State) :
    (scaleState q hq Δ σ).1 = (q : ℝ) • (Δ σ).1 := rfl

theorem scaleState_trace (q : ℝ≥0) (hq : q ≤ 1) (Δ : CQState State d) :
    (scaleState q hq Δ).trace = q * Δ.trace := by
  apply CQState.trace_eq_of_hasSum_trace
  have ht (σ : State) : (scaleState q hq Δ σ).trace = q * (Δ σ).trace := by
    apply Subtype.ext
    simp [scaleState_apply, HermitianMat.trace_smul]
  simpa only [ht] using Δ.hasSum_trace.mul_left q

theorem scaleState_expect (q : ℝ≥0) (hq : q ≤ 1) (Δ : CQState State d)
    (Θ : CQAssertion State d) :
    expect (scaleState q hq Δ) Θ = (q : ℝ) * expect Δ Θ := by
  unfold expect
  rw [← tsum_mul_left]
  exact tsum_congr fun σ ↦ by simp [scaleState_apply]

variable {ν : Type*} [Fintype ν]

/-- Nonnegative version of one probability simplex coordinate. -/
def nnWeight (v : ν → ℝ) (hv : v ∈ weights ν) (j : ν) : ℝ≥0 := ⟨v j, hv.1 j⟩

theorem nnWeight_le_one (v : ν → ℝ) (hv : v ∈ weights ν) (j : ν) :
    nnWeight v hv j ≤ 1 := by
  change v j ≤ (1 : ℝ)
  rw [← hv.2]
  exact Finset.single_le_sum (fun k _ ↦ hv.1 k) (Finset.mem_univ j)

/-- The actual input component bearing its assigned prior probability. -/
noncomputable def weightedState (v : ν → ℝ) (hv : v ∈ weights ν)
    (inputs : ν → CQState State d) (j : ν) : CQState State d :=
  scaleState (nnWeight v hv j) (nnWeight_le_one v hv j) (inputs j)

theorem weightedState_trace_sum (v : ν → ℝ) (hv : v ∈ weights ν)
    (inputs : ν → CQState State d) (hn : ∀ j, (inputs j).trace = 1) :
    ∑ j, (weightedState v hv inputs j).trace = 1 := by
  simp only [weightedState, scaleState_trace, hn, mul_one]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, NNReal.coe_one]
  exact hv.2

/-- The actual normalized state produced by drawing a finite input
preparation according to a probability prior and forgetting its label.
No finiteness of the classical state space is required. -/
noncomputable def mixInputs (v : ν → ℝ) (hv : v ∈ weights ν)
    (inputs : ν → CQState State d) (hn : ∀ j, (inputs j).trace = 1) : CQState State d :=
  CQState.sum (weightedState v hv inputs) (weightedState_trace_sum v hv inputs hn).le

theorem mixInputs_trace (v : ν → ℝ) (hv : v ∈ weights ν)
    (inputs : ν → CQState State d) (hn : ∀ j, (inputs j).trace = 1) :
    (mixInputs v hv inputs hn).trace = 1 := by
  rw [mixInputs, CQState.trace_sum, weightedState_trace_sum v hv inputs hn]

/-- Every actual CQ expectation of that mixture is the prior-weighted
sum of the input expectations. -/
theorem mixInputs_expect (v : ν → ℝ) (hv : v ∈ weights ν)
    (inputs : ν → CQState State d) (hn : ∀ j, (inputs j).trace = 1)
    (Θ : CQAssertion State d) :
    expect (mixInputs v hv inputs hn) Θ = ∑ j, v j * expect (inputs j) Θ := by
  rw [mixInputs, expect_state_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact scaleState_expect (nnWeight v hv j) (nnWeight_le_one v hv j) (inputs j) Θ

end Mixtures

section GlobalPath

variable {Var : Type} {d : ℕ} {ι κ : Type*} [DecidableEq Var] [NeZero d]
variable [Fintype ι] [Fintype κ] [Nonempty κ]
variable {ss : List (Stage Var d ι)}
variable (paths : κ → ChoicePath ss) (Θ : CQAssertion (Store Var) d)

/-- Actual loss for one retained path and one actual CQ input. -/
noncomputable def inputLoss (Δ : CQState (Store Var) d) (i : κ) : ℝ :=
  expect Δ (sequenceWP (ss.map Stage.original) Θ) -
    expect Δ (sequenceWP (paths i).programs Θ)

omit [Fintype κ] [Nonempty κ] in
theorem inputLoss_mixed {ν : Type*} [Fintype ν] (v : ν → ℝ) (hv : v ∈ weights ν)
    (inputs : ν → CQState (Store Var) d) (hn : ∀ j, (inputs j).trace = 1) (i : κ) :
    inputLoss paths Θ (mixInputs v hv inputs hn) i =
      ∑ j, v j * pathLoss paths inputs Θ i j := by
  simp only [inputLoss, pathLoss, mixInputs_expect, mul_sub, Finset.sum_sub_distrib]

/-- Finite test feasibility is a direct consumer of the existing
correlated path minimax theorem, because the prior is a real CQ state. -/
theorem finite_cover {ν : Type*} [Finite ν] [Nonempty ν]
    (inputs : ν → CQState (Store Var) d) (hn : ∀ j, (inputs j).trace = 1) (δ : ℝ)
    (h : ∀ Δ : CQState (Store Var) d, Δ.trace = 1 → ∃ i, inputLoss paths Θ Δ i ≤ δ) :
    ∃ w : κ → ℝ, w ∈ weights κ ∧ ∀ j, ∑ i, w i * inputLoss paths Θ (inputs j) i ≤ δ := by
  let _ : Fintype ν := Fintype.ofFinite ν
  apply (correlated_feasible_iff paths inputs Θ δ).2
  intro v hv
  obtain ⟨i, hi⟩ := h (mixInputs v hv inputs hn) (mixInputs_trace v hv inputs hn)
  rw [inputLoss_mixed paths Θ v hv inputs hn i] at hi
  exact ⟨i, hi⟩

/-- Compact finite-intersection lift: a single prior on the finite path
menu works on *all* normalized CQ states, no matter how many stores.
Only the simplex is a compact topological space in this proof. -/
theorem global_weighted_cover (δ : ℝ)
    (h : ∀ Δ : CQState (Store Var) d, Δ.trace = 1 → ∃ i, inputLoss paths Θ Δ i ≤ δ) :
    ∃ w : κ → ℝ, w ∈ weights κ ∧
      ∀ Δ : CQState (Store Var) d, Δ.trace = 1 → ∑ i, w i * inputLoss paths Θ Δ i ≤ δ := by
  classical
  let Norm := {Δ : CQState (Store Var) d // Δ.trace = 1}
  let C (Δ : Norm) : Set (κ → ℝ) :=
    {w | ∑ i, w i * inputLoss paths Θ Δ.1 i ≤ δ}
  have hc (Δ : Norm) : IsClosed (C Δ) := by
    unfold C
    exact isClosed_le (by fun_prop) continuous_const
  have hf (u : Finset Norm) : (weights κ ∩ ⋂ j ∈ u, C j).Nonempty := by
    by_cases hu : u.Nonempty
    · let _ : Nonempty (↥u) := ⟨⟨hu.choose, hu.choose_spec⟩⟩
      let inputs (j : ↥u) : CQState (Store Var) d := j.1.1
      have hn (j : ↥u) : (inputs j).trace = 1 := j.1.2
      obtain ⟨w, hw, hall⟩ := finite_cover paths Θ inputs hn δ h
      refine ⟨w, hw, Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun hj ↦ ?_⟩
      exact hall ⟨j, hj⟩
    · have hu' : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      refine ⟨Pi.single (Classical.choice ‹Nonempty κ›) 1, weights_single _, ?_⟩
      simp [hu']
  have hk : IsCompact (weights κ) := weights_compact
  obtain ⟨w, hw, hwAll⟩ := hk.inter_iInter_nonempty C hc hf
  exact ⟨w, hw, fun Δ hΔ ↦ Set.mem_iInter.mp hwAll ⟨Δ, hΔ⟩⟩

/-- Native operator completeness: global normalized-state path tests
give one common Loewner witness across every store. -/
theorem global_storewise_complete (δ : ℝ)
    (h : ∀ Δ : CQState (Store Var) d, Δ.trace = 1 → ∃ i, inputLoss paths Θ Δ i ≤ δ) :
    ∃ w : κ → ℝ, w ∈ weights κ ∧
      StorewiseWitness (fun i ↦ sequenceWP (paths i).programs Θ)
        (sequenceWP (ss.map Stage.original) Θ) w δ := by
  obtain ⟨w, hw, hall⟩ := global_weighted_cover paths Θ δ h
  refine ⟨w, hw, fun σ ↦ sub_nonneg.mp ?_⟩
  apply nonneg_of_normalized_tests
  intro ρ hρ
  have hh := hall (pointState σ ρ) (by rw [trace_pointState, hρ])
  simp only [inputLoss, expect_pointState, score, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hw.2, one_mul] at hh
  have ht : ρ.1.trace = 1 := by
    have he := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hρ
    simpa using he
  rw [HermitianMat.inner_sub_right, HermitianMat.inner_add_left,
    HermitianMat.inner_smul_left, HermitianMat.one_inner, ht, mul_one]
  simp only [mixture, sum_inner, HermitianMat.inner_smul_left]
  linarith only [hh]

/-- All normalized-input path tests hold iff one common mixture
certifies the entire CQ assertion in storewise operator order. -/
theorem global_witness_iff (δ : ℝ) :
    (∀ Δ : CQState (Store Var) d, Δ.trace = 1 → ∃ i, inputLoss paths Θ Δ i ≤ δ) ↔
    (∃ w : κ → ℝ, w ∈ weights κ ∧
      StorewiseWitness (fun i ↦ sequenceWP (paths i).programs Θ)
        (sequenceWP (ss.map Stage.original) Θ) w δ) := by
  constructor
  · exact global_storewise_complete paths Θ δ
  · rintro ⟨w, hw, hdom⟩ Δ hΔ
    have hh := common_loss (fun i ↦ sequenceWP (paths i).programs Θ)
      (sequenceWP (ss.map Stage.original) Θ) w hw.1 hw.2 δ hdom Δ
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      Finset.univ_nonempty (fun i ↦ expect Δ (sequenceWP (paths i).programs Θ))
    change commonBest (fun i ↦ sequenceWP (paths i).programs Θ) Δ =
      expect Δ (sequenceWP (paths i).programs Θ) at hi
    rw [hi, hΔ, NNReal.coe_one, mul_one] at hh
    exact ⟨i, by unfold inputLoss; linarith only [hh]⟩

omit [Fintype κ] in
/-- The same global certificate provides a sharp trace-normalized
loss bound on even subnormalized actual CQ inputs. -/
theorem global_subnormalized [Finite κ] (δ : ℝ)
    (h : ∀ Δ : CQState (Store Var) d, Δ.trace = 1 → ∃ i, inputLoss paths Θ Δ i ≤ δ)
    (Δ : CQState (Store Var) d) :
    ∃ i, inputLoss paths Θ Δ i ≤ δ * (Δ.trace : ℝ) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨w, hw, hdom⟩ := global_storewise_complete paths Θ δ h
  have hh := common_loss (fun i ↦ sequenceWP (paths i).programs Θ)
    (sequenceWP (ss.map Stage.original) Θ) w hw.1 hw.2 δ hdom Δ
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (fun i ↦ expect Δ (sequenceWP (paths i).programs Θ))
  change commonBest (fun i ↦ sequenceWP (paths i).programs Θ) Δ =
    expect Δ (sequenceWP (paths i).programs Θ) at hi
  rw [hi] at hh
  exact ⟨i, by unfold inputLoss; linarith only [hh]⟩

end GlobalPath

end HorizonPruning.Global
