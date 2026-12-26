/-
Copyright 2026 Sven Hardy Benson. Apache-2.0.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning
public import QuantumComputation.QuantumHoareLogic.PruningTransport.Examples

@[expose] public section

open Operator EffectEnvelope PruningTransport
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation ComplexOrder

namespace HorizonPruning.Examples

/-- Survival probability of a scalar Kraus amplitude. -/
noncomputable def survive (r : unitInterval) : ℝ := (r : ℝ)^2

theorem survive_nonneg (r : unitInterval) : 0 ≤ survive r := by
  unfold survive
  positivity
theorem survive_le_one (r : unitInterval) : survive r ≤ 1 := by
  unfold survive
  nlinarith [r.2.1, r.2.2, mul_nonneg r.2.1 (sub_nonneg.mpr r.2.2)]

/-- Every real survival probability in the unit interval is realized by
an amplitude in the unit interval, including both endpoints. -/
theorem survive_realize (q : unitInterval) : ∃ r : unitInterval, survive r = (q : ℝ) := by
  let t := Real.sqrt (q : ℝ)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = (q : ℝ) := Real.sq_sqrt q.2.1
  have ht1 : t ≤ 1 := by
    by_contra! h
    nlinarith [sq_nonneg (t-1), q.2.2]
  exact ⟨⟨t, ht0, ht1⟩, ht2⟩

/-- One-dimensional incomplete quantum measurement with one recorded outcome.
Its sole Kraus amplitude is r, so its survival probability is r². -/
noncomputable def lossMeasurement (r : unitInterval) : Measurement 1 1 := by
  let M : Operator 1 := Matrix.of fun _ _ ↦ ((r : ℝ) : ℂ)
  refine ⟨fun _ ↦ M, ?_⟩
  rw [Fin.sum_univ_one, Matrix.le_iff]
  have hmat : 1 - Mᴴ * M =
      Matrix.diagonal (fun _ : Fin 1 ↦ ((1 - survive r : ℝ) : ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, survive, pow_two]
  rw [hmat, Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast sub_nonneg.mpr (survive_le_one r)

/-- The original program records the sole outcome without losing trace. -/
def resetStore : QProg Unit 1 := .assign () (fun _ ↦ 0)

/-- The retained program records the same outcome, with a trace-decreasing
scalar Kraus measurement instead of a deterministic assignment. -/
noncomputable def lossProgram (r : unitInterval) : QProg Unit 1 :=
  .qMeasure () (lossMeasurement r)

/-- Actual scalar Kraus weakest precondition, for every continuation and store.
Both original and retained programs perform the same store update. -/
theorem loss_wp (r : unitInterval) (Θ : CQAssertion (Store Unit) 1) (σ : Store Unit) :
    (wp (lossProgram r) Θ σ).1 = survive r • (wp resetStore Θ σ).1 := by
  apply HermitianMat.ext
  rw [lossProgram, resetStore, wp_qMeasure, wp_assign]
  simp only [CQAssertion.qMeasure, CQAssertion.subst_apply, HermitianMat.mat_smul]
  with_unfolding_all
    rw [CQAssertion.sum_apply, Observable.sum_coe, Fin.sum_univ_one,
      CQAssertion.conj_apply, Observable.conj_coe, HermitianMat.conj_apply_mat,
      Matrix.conjTranspose_conjTranspose]
  change ((lossMeasurement r).1 0)ᴴ * (Θ (σ.subst () (fun _ ↦ 0))).1.mat *
      (lossMeasurement r).1 0 = survive r • (Θ (σ.subst () (fun _ ↦ 0))).1.mat
  ext i j
  fin_cases i
  fin_cases j
  simp [lossMeasurement, Matrix.mul_apply, Matrix.conjTranspose_apply, survive, pow_two,
    mul_comm, mul_left_comm, mul_assoc]

/-- The loss program's actual trace is the input trace multiplied by r². -/
theorem loss_trace (r : unitInterval) (Δ : CQState (Store Unit) 1) :
    (((interp (lossProgram r)).toStateFun Δ).trace : ℝ) = survive r * (Δ.trace : ℝ) := by
  have h := expect_eq_mul_of_apply_eq_smul Δ (survive r)
    (Θ := wp (lossProgram r) (⊤ : CQAssertion (Store Unit) 1))
    (Ψ := wp resetStore (⊤ : CQAssertion (Store Unit) 1))
    (fun σ ↦ loss_wp r ⊤ σ)
  rw [expect_wp (lossProgram r) Δ, expect_top] at h
  simpa [resetStore, wp_assign, expect_top] using h

/-- A scalar stage with one retained action, whose certificate holds for
every quantum/classical continuation, at tolerance 1−r². -/
noncomputable def scalarStage (r : unitInterval) : Stage Unit 1 (Fin 1) where
  original := resetStore
  retained := fun _ ↦ lossProgram r
  tolerance := 1 - survive r
  nonneg := sub_nonneg.mpr (survive_le_one r)
  uniform Θ := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, ?_⟩
    intro σ
    simp only [mixture, Fin.sum_univ_one, one_smul, loss_wp]
    let E := (wp resetStore Θ σ).1
    have he : E ≤ 1 := (wp resetStore Θ σ).2.2
    have h := smul_le_smul_of_nonneg_left he (sub_nonneg.mpr (survive_le_one r))
    calc
      E = survive r • E + (1 - survive r) • E := by
        rw [← add_smul]
        simp
      _ ≤ survive r • E + (1 - survive r) • 1 := by gcongr

/-- The product of actual scalar survival probabilities. -/
noncomputable def survivalProduct : List unitInterval → ℝ
  | [] => 1
  | r :: rs => survive r * survivalProduct rs

/-- A retained choice path through the single-action scalar stages. -/
noncomputable def scalarPath : (rs : List unitInterval) → ChoicePath (rs.map scalarStage)
  | [] => .nil
  | _ :: rs => .cons 0 (scalarPath rs)

theorem scalarPath_programs (rs : List unitInterval) :
    (scalarPath rs).programs = rs.map lossProgram := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change lossProgram r :: (scalarPath rs).programs = lossProgram r :: rs.map lossProgram
    rw [ih]

theorem scalar_original_accept (rs : List unitInterval) (Δ : CQState (Store Unit) 1) :
    expect Δ (sequenceWP ((rs.map scalarStage).map Stage.original) ⊤) = Δ.trace := by
  have h : sequenceWP ((rs.map scalarStage).map Stage.original)
      (⊤ : CQAssertion (Store Unit) 1) = ⊤ := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      change wp resetStore (sequenceWP ((rs.map scalarStage).map Stage.original) ⊤) = ⊤
      rw [ih]
      simp [resetStore, wp_assign]
  rw [h, expect_top]

/-- Exact acceptance of the retained sequence is the product of the actual
survival probabilities times input trace. -/
theorem scalar_retained_accept (rs : List unitInterval) (Δ : CQState (Store Unit) 1) :
    expect Δ (sequenceWP (rs.map lossProgram) ⊤) = survivalProduct rs * (Δ.trace : ℝ) := by
  induction rs generalizing Δ with
  | nil => simp [sequenceWP, survivalProduct, expect_top]
  | cons r rs ih =>
    change expect Δ (wp (lossProgram r) (sequenceWP (rs.map lossProgram) ⊤)) =
      (survive r * survivalProduct rs) * (Δ.trace : ℝ)
    rw [expect_wp, ih, loss_trace]
    ring

/-- The actual trace-weighted ledger telescopes to the exact lost mass. -/
theorem scalar_trace_ledger (rs : List unitInterval) (Δ : CQState (Store Unit) 1) :
    (scalarPath rs).traceLedger Δ = (1 - survivalProduct rs) * (Δ.trace : ℝ) := by
  induction rs generalizing Δ with
  | nil => simp [scalarPath, ChoicePath.traceLedger, survivalProduct]
  | cons r rs ih =>
    change (1 - survive r) * (Δ.trace : ℝ) +
      (scalarPath rs).traceLedger ((interp (lossProgram r)).toStateFun Δ) =
        (1 - survive r * survivalProduct rs) * (Δ.trace : ℝ)
    rw [ih, loss_trace]
    ring

/-- The general upper bound is attained, for every finite list of scalar
survival amplitudes, by actual quantum programs (not a numeric surrogate). -/
theorem scalar_horizon_sharp (rs : List unitInterval) (Δ : CQState (Store Unit) 1) :
    expect Δ (sequenceWP ((rs.map scalarStage).map Stage.original) ⊤) -
      expect Δ (sequenceWP (scalarPath rs).programs ⊤) =
        (scalarPath rs).traceLedger Δ := by
  rw [scalar_original_accept, scalarPath_programs, scalar_retained_accept, scalar_trace_ledger]
  ring

open PruningTransport.Examples

/-- A witness at one diagonal postcondition is not a uniform continuation
witness. Identity and Z coincide there exactly. -/
theorem diagonal_only_witness :
    StorewiseWitness (fun _ : Fin 1 ↦ wp (.qAssign Qubit.Z) diagonalTarget)
      (wp .skip diagonalTarget) (fun _ ↦ 1) 0 := by
  intro σ
  rw [← diagonal_phase_unchanged]
  simp [mixture]

/-- No tolerance below one can replace identity by Z uniformly over
continuations, despite their equality on the diagonal postcondition. -/
theorem phase_uniform_impossible (δ : ℝ) (hδ : 0 ≤ δ) (hlt : δ < 1) :
    ¬ (∀ Θ : CQAssertion (Store Empty) 2, ∃ w : Fin 1 → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      StorewiseWitness (fun _ ↦ wp (.qAssign Qubit.Z) Θ) (wp .skip Θ) w δ) := by
  intro h
  obtain ⟨w, hw, hsum, hdom⟩ := h plusTarget
  have hh := weighted_loss (fun _ : Fin 1 ↦ wp (.qAssign Qubit.Z) plusTarget)
    (wp .skip plusTarget) w hw hsum δ hdom plusInput
  rw [phase_postcondition_falsifier.1, Fin.sum_univ_one,
    phase_postcondition_falsifier.2, mul_zero, zero_add] at hh
  have ht : (plusInput.trace : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr plusInput.trace_le_one
  have hm := mul_le_mul_of_nonneg_left ht hδ
  linarith

end HorizonPruning.Examples
