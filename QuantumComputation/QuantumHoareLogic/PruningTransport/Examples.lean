/-
Copyright 2026 Sven Hardy Benson. Apache-2.0.
-/
module

public import QuantumComputation.QuantumHoareLogic.PruningTransport
public import QuantumComputation.QuantumHoareLogic.ConfidenceRegion.Pauli
public import QuantumComputation.QuantumHoareLogic.InformationEnvelope.Examples

@[expose] public section

open Operator EffectEnvelope PruningTransport
open EffectEnvelope.Examples
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace PruningTransport.Examples

/-- Two actually distinguishable classical stores. -/
def storeAt (i : Fin 2) : Store Unit := fun _ ↦ i.val

/-- Each branch carries half the mass of a one-dimensional quantum state. -/
noncomputable def branchAt (i : Fin 2) : CQState (Store Unit) 1 :=
  pointState (storeAt i) (PartialDensityOperator.single 0 half)

theorem branchAt_trace (i : Fin 2) : (branchAt i).trace = (1/2 : ℝ≥0) := by
  rw [branchAt, trace_pointState, PartialDensityOperator.trace_single]
  apply Subtype.ext
  change (1/2 : ℝ) = ((1/2 : ℝ≥0) : ℝ)
  norm_num

theorem branchAt_cap : ∑ i, (branchAt i).trace ≤ 1 := by
  norm_num [branchAt_trace, Fin.sum_univ_two]

/-- A normalized classical-quantum state with the two equally weighted stores. -/
noncomputable def twoStores : CQState (Store Unit) 1 := CQState.sum branchAt branchAt_cap

theorem twoStores_trace : twoStores.trace = 1 := by
  norm_num [twoStores, CQState.trace_sum, branchAt_trace, Fin.sum_univ_two]

/-- The action whose label agrees with the observed classical store. -/
def storeAction (σ : Store Unit) : Fin 2 := if σ () = 0 then 0 else 1

theorem storeAction_at (i : Fin 2) : storeAction (storeAt i) = i := by
  fin_cases i <;> norm_num [storeAt, storeAction]

/-- A menu with complementary classical success events. -/
noncomputable def storeMenu (i : Fin 2) : CQAssertion (Store Unit) 1 :=
  fun σ ↦ if i = storeAction σ then ⊤ else ⊥

theorem branchAt_score (i j : Fin 2) :
    expect (branchAt i) (storeMenu j) = if i = j then 1/2 else 0 := by
  rw [branchAt, expect_pointState]
  unfold storeMenu
  rw [storeAction_at]
  by_cases h : i = j
  · subst j
    simp [score, PartialDensityOperator.single, half, HermitianMat.one_inner]
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', score]

theorem storeMenu_score (j : Fin 2) : expect twoStores (storeMenu j) = 1/2 := by
  unfold twoStores
  rw [expect_state_sum]
  fin_cases j <;> norm_num [Fin.sum_univ_two, branchAt_score]

/-- A single hidden-store action attains one half. -/
theorem hidden_store_value : commonBest storeMenu twoStores = 1/2 := by
  unfold commonBest
  exact Finset.sup'_eq_of_forall _ _ fun i _ ↦ storeMenu_score i

/-- Recorded store-dependent weights witness zero loss uniformly over stores. -/
theorem store_dependent_witness (σ : Store Unit) :
    ∃ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (1 : HermitianMat (Fin 1) ℂ) ≤ mixture (fun i ↦ storeMenu i σ) w := by
  refine ⟨fun i ↦ if i = storeAction σ then 1 else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = storeAction σ <;> simp [h]
  · simp
  · simp [mixture, storeMenu]

/-- The recorded-store selector attains one; the distinction is actual
classical information, not hidden quantum-state inspection. -/
theorem observed_store_value :
    expect twoStores (fun σ ↦ storeMenu (storeAction σ) σ) = 1 := by
  have h : (fun σ ↦ storeMenu (storeAction σ) σ) = (⊤ : CQAssertion (Store Unit) 1) := by
    funext σ
    simp [storeMenu]
  rw [h, expect_top, twoStores_trace, NNReal.coe_one]

/-- A prefix aborts one of the two stores and leaves the other unchanged. -/
def retainZeroStore : QProg Unit 1 :=
  .qIf (fun σ ↦ σ () = 0) .skip .abort

private theorem retained_top :
    wp retainZeroStore (⊤ : CQAssertion (Store Unit) 1) = storeMenu 0 := by
  rw [retainZeroStore, wp_qIf, wp_skip, wp_abort]
  funext σ
  by_cases h : σ () = 0 <;> simp [storeMenu, storeAction, h]

theorem retained_trace : ((interp retainZeroStore).toStateFun twoStores).trace = 1/2 := by
  have h := expect_wp retainZeroStore twoStores (⊤ : CQAssertion (Store Unit) 1)
  rw [retained_top, storeMenu_score, expect_top] at h
  apply Subtype.ext
  exact h.symm

/-- Output trace gives a sharp 1/2 loss while the input trace is one.
The retained assertion is zero; the removed assertion is top. -/
theorem sharp_output_charge :
    expect twoStores (wp retainZeroStore (⊤ : CQAssertion (Store Unit) 1)) -
      expect twoStores (wp retainZeroStore (⊥ : CQAssertion (Store Unit) 1)) =
        (((interp retainZeroStore).toStateFun twoStores).trace : ℝ) := by
  have hb : wp retainZeroStore (⊥ : CQAssertion (Store Unit) 1) = ⊥ := by
    rw [retainZeroStore, wp_qIf, wp_skip, wp_abort]
    funext σ; simp
  rw [retained_top, storeMenu_score, hb, expect_bot, retained_trace]
  norm_num

/-- The plus eigenstate of Pauli X, as an actual normalized density operator. -/
noncomputable def plusDensity : 𝒟 (Fin 2) :=
  ⟨(pauliMenu (1, 0)).1, (pauliMenu (1, 0)).2.1, (pauli_trace (1, 0)).le⟩

/-- A single no-variable store carrying that plus state. -/
noncomputable def plusInput : CQState (Store Empty) 2 :=
  pointState InformationEnvelope.Examples.emptyStore plusDensity

/-- The plus-eigenstate terminal effect. -/
noncomputable def plusTarget : CQAssertion (Store Empty) 2 :=
  fun _ ↦ pauliMenu (1, 0)

/-- The zero computational projector as a terminal effect. -/
noncomputable def diagonalTarget : CQAssertion (Store Empty) 2 :=
  fun _ ↦ Observable.single 0 1

/-- Phase Z and identity have exactly the same pullback of the diagonal effect. -/
theorem diagonal_phase_unchanged :
    wp (.qAssign Qubit.Z : QProg Empty 2) diagonalTarget = wp .skip diagonalTarget := by
  rw [wp_qAssign, wp_skip]
  funext σ
  apply Subtype.ext
  apply HermitianMat.ext
  rw [CQAssertion.qAssign_apply_mat]
  matrix_expand [diagonalTarget, Observable.single, HermitianMat.single, Qubit.Z,
    Matrix.single_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two]

private theorem plus_phase_mat (σ : Store Empty) :
    (wp (.qAssign Qubit.Z : QProg Empty 2) plusTarget σ).1.mat =
      !![1/2, -1/2; -1/2, 1/2] := by
  rw [wp_qAssign, CQAssertion.qAssign_apply_mat]
  change Qubit.Z.valᴴ * (pauliMenu (1, 0)).1.mat * Qubit.Z.val = _
  rw [ConfidenceRegion.Pauli.pauli_zero_mat]
  matrix_expand [Qubit.Z, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two]

/-- The same two programs are distinguishable at a different postcondition.
Agreement at one postcondition is not channel refinement. -/
theorem phase_postcondition_falsifier :
    expect plusInput (wp (.skip : QProg Empty 2) plusTarget) = 1 ∧
    expect plusInput (wp (.qAssign Qubit.Z : QProg Empty 2) plusTarget) = 0 := by
  constructor
  · rw [plusInput, expect_pointState, wp_skip, score, HermitianMat.inner_eq_re_trace]
    change ((pauliMenu (1, 0)).1.mat * (pauliMenu (1, 0)).1.mat).trace.re = 1
    rw [ConfidenceRegion.Pauli.pauli_zero_mat]
    norm_num [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rw [plusInput, expect_pointState, score, HermitianMat.inner_eq_re_trace]
    change ((wp (.qAssign Qubit.Z : QProg Empty 2) plusTarget
      InformationEnvelope.Examples.emptyStore).1.mat * (pauliMenu (1, 0)).1.mat).trace.re = 0
    rw [plus_phase_mat, ConfidenceRegion.Pauli.pauli_zero_mat]
    norm_num [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end PruningTransport.Examples
