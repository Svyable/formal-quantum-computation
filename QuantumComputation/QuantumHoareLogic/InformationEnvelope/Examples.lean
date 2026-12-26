/-
Copyright 2026 Sven Hardy Benson

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputation.QuantumHoareLogic.InformationEnvelope
public import QuantumComputation.Circuits.Gates

/-! # Sharp information premium for a recorded qubit preparation
The two preparations are the computational basis states with mass one half each.
The menu contains the identity and Pauli X. The target is the zero basis projector.
A controller with the preparation label can always achieve the target; a controller
restricted to one menu action achieves one half. This is about access to an
externally recorded label, not a claim that arbitrary decompositions are observable.
-/

@[expose] public section

open Operator QProg
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace InformationEnvelope.Examples

/-- The unique store without classical variables. -/
def emptyStore : Store Empty := fun x ↦ nomatch x

theorem store_eq (σ : Store Empty) : σ = emptyStore := by
  funext x
  exact x.elim

/-- Exact half-weight used in the two preparation branches. -/
noncomputable def half : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

/-- A half-weight actual computational basis state. -/
noncomputable def basisBranch (i : Fin 2) : CQState (Store Empty) 2 :=
  ⟨fun _ ↦ PartialDensityOperator.single i half,
    ⟨(PartialDensityOperator.single i half).trace,
      hasSum_single emptyStore (fun σ h ↦ (h (store_eq σ)).elim),
      PartialDensityOperator.trace_le_one _⟩⟩

theorem trace_basisBranch (i : Fin 2) : (basisBranch i).trace = (1/2 : ℝ≥0) := by
  rw [CQState.trace_eq_tsum, tsum_eq_single emptyStore (fun σ h ↦ (h (store_eq σ)).elim)]
  change (PartialDensityOperator.single i half).trace = _
  rw [PartialDensityOperator.trace_single]
  apply Subtype.ext
  change (1/2 : ℝ) = ((1/2 : ℝ≥0) : ℝ)
  norm_num

theorem trace_basis_sum : ∑ i, (basisBranch i).trace = 1 := by
  norm_num [trace_basisBranch, Fin.sum_univ_two]

theorem trace_basis_cap : ∑ i, (basisBranch i).trace ≤ 1 := trace_basis_sum.le

/-- The identity and actual Pauli-X menu. -/
def qubitMenu (a : Fin 2) : QProg Empty 2 :=
  if a = 0 then .skip else .qAssign Qubit.X

/-- The zero computational basis projector is the desired terminal effect. -/
noncomputable def zeroTarget : CQAssertion (Store Empty) 2 :=
  fun _ ↦ Observable.single 0 1

private theorem expect_basis (i j : Fin 2) :
    expect (basisBranch i) (fun _ ↦ Observable.single j 1) =
      if i = j then 1/2 else 0 := by
  rw [expect_eq_tsum, tsum_eq_single emptyStore (fun σ h ↦ (h (store_eq σ)).elim)]
  change ⟪(Observable.single j 1).1, (PartialDensityOperator.single i half).1⟫_ℝ = _
  apply Complex.ofReal_injective
  rw [← Complex.coe_algebraMap, HermitianMat.inner_eq_trace_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [Observable.single, PartialDensityOperator.single, half, Matrix.trace,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

private theorem flip_target :
    wp (.qAssign Qubit.X : QProg Empty 2) zeroTarget =
      (fun _ ↦ Observable.single 1 1) := by
  rw [wp_qAssign]
  funext σ
  apply Subtype.ext
  apply HermitianMat.ext
  rw [CQAssertion.qAssign_apply_mat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zeroTarget, Observable.single, HermitianMat.single, Qubit.X,
      Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

/-- Matrix- and WP-checked score table, not an assumed numerical model. -/
theorem branchScore_qubit (i a : Fin 2) :
    branchScore basisBranch qubitMenu zeroTarget i a = if i = a then 1/2 else 0 := by
  fin_cases a
  · change expect (basisBranch i) (wp (.skip : QProg Empty 2) zeroTarget) = _
    rw [wp_skip]
    exact expect_basis i 0
  · change expect (basisBranch i) (wp (.qAssign Qubit.X : QProg Empty 2) zeroTarget) = _
    rw [flip_target]
    exact expect_basis i 1

theorem rowBest_qubit (i : Fin 2) : rowBest basisBranch qubitMenu zeroTarget i = 1/2 := by
  apply le_antisymm
  · unfold rowBest
    apply Finset.sup'_le
    intro a _
    rw [branchScore_qubit]
    split <;> norm_num
  · simpa [branchScore_qubit] using branchScore_le_rowBest basisBranch qubitMenu zeroTarget i i

theorem coarseScore_qubit (a : Fin 2) :
    coarseScore basisBranch trace_basis_cap qubitMenu zeroTarget a = 1/2 := by
  rw [coarseScore_eq_sum]
  fin_cases a <;> norm_num [Fin.sum_univ_two, branchScore_qubit]

/-- The actual optimal score with a recorded preparation label is one. -/
theorem fineValue_qubit : fineValue basisBranch qubitMenu zeroTarget = 1 := by
  norm_num [fineValue, Fin.sum_univ_two, rowBest_qubit]

/-- Without the recorded preparation label, one menu action achieves one half. -/
theorem coarseValue_qubit :
    coarseValue basisBranch trace_basis_cap qubitMenu zeroTarget = 1/2 := by
  unfold coarseValue
  exact Finset.sup'_eq_of_forall _ _ fun a _ ↦ coarseScore_qubit a

theorem qubit_informationPremium :
    fineValue basisBranch qubitMenu zeroTarget -
      coarseValue basisBranch trace_basis_cap qubitMenu zeroTarget = 1/2 := by
  rw [fineValue_qubit, coarseValue_qubit]
  norm_num

end InformationEnvelope.Examples
