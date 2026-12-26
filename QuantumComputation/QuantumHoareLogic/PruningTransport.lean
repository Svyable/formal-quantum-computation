/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy at https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import QuantumComputation.QuantumHoareLogic.ConfidenceRegion
public import QuantumComputation.QuantumHoareLogic.WP

/-! # Program transport of quantum menu pruning

A common mixture certificate across classical stores transports through an
arbitrary program's weakest precondition. The exact error is charged to the
output trace, not to a unit-mass fictitious output. Observable store-dependent
weights are a different decision model, in which the selected action may depend
on the recorded store. No maximum of noncommuting effects is assumed.
-/

@[expose] public section

open Operator EffectEnvelope QProg QMonad QMonad.Q
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace PruningTransport

variable {State : Type*} {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A common-weight Loewner certificate for a whole classical-quantum assertion. -/
def StorewiseWitness (A : ι → CQAssertion State d) (E : CQAssertion State d)
    (w : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ σ, (E σ).1 ≤ mixture (fun i ↦ A i σ) w + δ • 1

/-- The retained menu uses one common action over the output distribution. -/
noncomputable def commonBest (A : ι → CQAssertion State d) (Δ : CQState State d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ expect Δ (A i))

theorem expect_le_commonBest (A : ι → CQAssertion State d) (Δ : CQState State d) (i : ι) :
    expect Δ (A i) ≤ commonBest A Δ :=
  Finset.le_sup' (fun i ↦ expect Δ (A i)) (Finset.mem_univ i)

omit [Nonempty ι] in
/-- Storewise matrix dominance implies weighted aggregate expectation dominance,
without assuming finite classical state space. -/
theorem weighted_loss (A : ι → CQAssertion State d) (E : CQAssertion State d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (δ : ℝ) (hdom : StorewiseWitness A E w δ) (Δ : CQState State d) :
    expect Δ E ≤ (∑ i, w i * expect Δ (A i)) + δ * (Δ.trace : ℝ) := by
  let f : State → ℝ := fun σ ↦ ∑ i, w i * ⟪(A i σ).1, (Δ σ).1⟫_ℝ
  have hf0 (σ : State) : 0 ≤ f σ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (expect_term_nonneg Δ (A i) σ)
  have hf1 (σ : State) : f σ ≤ (Δ σ).1.trace := by
    calc
      f σ ≤ ∑ i, w i * (Δ σ).1.trace := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (expect_term_le_trace Δ (A i) σ) (hw i)
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hf : Summable f := Summable.of_nonneg_of_le hf0 hf1 Δ.summable_trace_val
  have hδ : Summable (fun σ ↦ δ * (Δ σ).1.trace) :=
    Δ.summable_trace_val.mul_left δ
  have hp (σ : State) :
      ⟪(E σ).1, (Δ σ).1⟫_ℝ ≤ f σ + δ * (Δ σ).1.trace := by
    calc
      _ ≤ ⟪mixture (fun i ↦ A i σ) w + δ • 1, (Δ σ).1⟫_ℝ :=
        HermitianMat.inner_mono' (Δ σ).2.1 (hdom σ)
      _ = _ := by simp [mixture, f, sum_inner, HermitianMat.inner_add_left,
          HermitianMat.inner_smul_left, HermitianMat.one_inner]
  rw [expect_eq_tsum]
  calc
    _ ≤ ∑' σ, (f σ + δ * (Δ σ).1.trace) :=
      (summable_expect Δ E).tsum_le_tsum hp (hf.add hδ)
    _ = (∑ i, w i * expect Δ (A i)) + δ * (Δ.trace : ℝ) := by
      rw [hf.tsum_add hδ, CQState.coe_trace_eq_tsum, tsum_mul_left]
      congr 1
      unfold f
      rw [Summable.tsum_finsetSum (fun i _ ↦ (summable_expect Δ (A i)).mul_left (w i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [tsum_mul_left, expect_eq_tsum]

/-- The same certificate bounds the best *single* common action, not a
statewise maximization with additional information. -/
theorem common_loss (A : ι → CQAssertion State d) (E : CQAssertion State d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (δ : ℝ) (hdom : StorewiseWitness A E w δ) (Δ : CQState State d) :
    expect Δ E ≤ commonBest A Δ + δ * (Δ.trace : ℝ) := by
  have hs : ∑ i, w i * expect Δ (A i) ≤ commonBest A Δ := by
    calc
      _ ≤ ∑ i, w i * commonBest A Δ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (expect_le_commonBest A Δ i) (hw i)
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  exact (weighted_loss A E w hw hsum δ hdom Δ).trans (by linarith only [hs])

/-- Concentrate an actual partial density operator in one classical store. -/
noncomputable def pointState (σ : State) (ρ : 𝒟 (Fin d)) : CQState State d := by
  classical
  refine ⟨fun τ ↦ if τ = σ then ρ else 0, ⟨ρ.trace, ?_, ρ.trace_le_one⟩⟩
  convert hasSum_single σ (f := fun τ : State ↦ (if τ = σ then ρ else 0).trace)
    (fun τ h ↦ by simp [h]) using 1
  simp

theorem trace_pointState (σ : State) (ρ : 𝒟 (Fin d)) :
    (pointState σ ρ).trace = ρ.trace := by
  classical
  rw [CQState.trace_eq_tsum, tsum_eq_single σ]
  · simp [pointState]
  · intro τ hτ
    simp [pointState, hτ]

theorem expect_pointState (σ : State) (ρ : 𝒟 (Fin d)) (E : CQAssertion State d) :
    expect (pointState σ ρ) E = score ρ (E σ) := by
  classical
  rw [expect_eq_tsum, tsum_eq_single σ]
  · simp [pointState, score]
  · intro τ hτ
    simp [pointState, hτ]

variable {Var : Type} [DecidableEq Var] [NeZero d]

omit [Nonempty ι] in
/-- Exact pullback expectation bound: the tolerance is charged only to
the trace of the actual output of the prefix program. -/
theorem wp_weighted_loss_output (p : QProg Var d)
    (A : ι → CQAssertion (Store Var) d) (E : CQAssertion (Store Var) d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (δ : ℝ) (hdom : StorewiseWitness A E w δ) (Δ : CQState (Store Var) d) :
    expect Δ (wp p E) ≤ (∑ i, w i * expect Δ (wp p (A i))) +
      δ * ((interp p).toStateFun Δ).trace := by
  simpa only [expect_wp] using weighted_loss A E w hw hsum δ hdom ((interp p).toStateFun Δ)

omit [Nonempty ι] in
/-- A trace-nonincreasing prefix preserves the original tolerable common-weight loss. -/
theorem wp_weighted_loss_input (p : QProg Var d)
    (A : ι → CQAssertion (Store Var) d) (E : CQAssertion (Store Var) d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hdom : StorewiseWitness A E w δ) (Δ : CQState (Store Var) d) :
    expect Δ (wp p E) ≤ (∑ i, w i * expect Δ (wp p (A i))) + δ * (Δ.trace : ℝ) := by
  have ht : (((interp p).toStateFun Δ).trace : ℝ) ≤ Δ.trace :=
    NNReal.coe_le_coe.mpr ((interp p).trace_toStateFun_le Δ)
  have hm := mul_le_mul_of_nonneg_left ht hδ
  exact (wp_weighted_loss_output p A E w hw hsum δ hdom Δ).trans
    (by linarith only [hm])

omit [Nonempty ι] in
/-- The actual pulled-back effects themselves satisfy the same Loewner
certificate. Test every normalized density matrix in a single input store,
then invoke the already-certified PSD self-duality test. -/
theorem wp_preserves_witness (p : QProg Var d)
    (A : ι → CQAssertion (Store Var) d) (E : CQAssertion (Store Var) d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hdom : StorewiseWitness A E w δ) :
    StorewiseWitness (fun i ↦ wp p (A i)) (wp p E) w δ := by
  intro σ
  apply sub_nonneg.mp
  apply nonneg_of_normalized_tests
  intro ρ hρ
  have hh := wp_weighted_loss_input p A E w hw hsum δ hδ hdom (pointState σ ρ)
  simp only [expect_pointState, trace_pointState, hρ, NNReal.coe_one, mul_one, score] at hh
  have ht : ρ.1.trace = 1 := by
    have hr := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) hρ
    simpa using hr
  rw [HermitianMat.inner_sub_right, HermitianMat.inner_add_left, HermitianMat.inner_smul_left,
    HermitianMat.one_inner, ht, mul_one]
  simp only [mixture, sum_inner, HermitianMat.inner_smul_left]
  linarith only [hh]

omit [NeZero d] in
/-- Observable-store menu selection. The action selector may depend on the
recorded store and on the specified input ensemble, but not on an unobserved
decomposition within a store. -/
theorem observable_store_loss (A : ι → CQAssertion State d) (E : CQAssertion State d)
    (w : State → ι → ℝ) (hw : ∀ σ i, 0 ≤ w σ i) (hsum : ∀ σ, ∑ i, w σ i = 1)
    (δ : ℝ) (hdom : ∀ σ, (E σ).1 ≤ mixture (fun i ↦ A i σ) (w σ) + δ • 1)
    (Δ : CQState State d) :
    ∃ a : State → ι, expect Δ E ≤ expect Δ (fun σ ↦ A (a σ) σ) + δ * (Δ.trace : ℝ) := by
  classical
  have hex (σ : State) : ∃ i, best (fun i ↦ A i σ) (Δ σ) = score (Δ σ) (A i σ) := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      Finset.univ_nonempty (fun i ↦ score (Δ σ) (A i σ))
    exact ⟨i, hi⟩
  let a (σ : State) := Classical.choose (hex σ)
  let Θ : CQAssertion State d := fun σ ↦ A (a σ) σ
  refine ⟨a, ?_⟩
  change expect Δ E ≤ expect Δ Θ + δ * (Δ.trace : ℝ)
  have hp (σ : State) :
      ⟪(E σ).1, (Δ σ).1⟫_ℝ ≤ ⟪(Θ σ).1, (Δ σ).1⟫_ℝ + δ * (Δ σ).1.trace := by
    have h := mixture_sound (fun i ↦ A i σ) (E σ) (w σ) (hw σ) (hsum σ)
      δ (hdom σ) (Δ σ)
    rw [Classical.choose_spec (hex σ)] at h
    exact h
  have hsumδ : Summable (fun σ ↦ δ * (Δ σ).1.trace) := Δ.summable_trace_val.mul_left δ
  rw [expect_eq_tsum, expect_eq_tsum]
  calc
    _ ≤ ∑' σ, (⟪(Θ σ).1, (Δ σ).1⟫_ℝ + δ * (Δ σ).1.trace) :=
      (summable_expect Δ E).tsum_le_tsum hp ((summable_expect Δ Θ).add hsumδ)
    _ = _ := by
      rw [(summable_expect Δ Θ).tsum_add hsumδ, CQState.coe_trace_eq_tsum, tsum_mul_left]

end PruningTransport
