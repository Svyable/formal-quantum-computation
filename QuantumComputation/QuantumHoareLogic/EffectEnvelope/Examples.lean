/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy at https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import QuantumComputation.QuantumHoareLogic.EffectEnvelope
public import QuantumComputation.Circuits.Gates

@[expose] public section

open Operator
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace

namespace EffectEnvelope.Examples

/-- One half as an exact unit-interval scalar. -/
noncomputable def half : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
/-- Three quarters as an exact unit-interval scalar. -/
noncomputable def threeQuarter : unitInterval := ⟨3/4, by norm_num, by norm_num⟩

/-- The constant effect I/2. -/
noncomputable def flatHalf : Observable (Fin 2) := Observable.diagonal (fun _ ↦ half)
/-- The constant effect 3I/4. -/
noncomputable def flatThreeQuarter : Observable (Fin 2) :=
  Observable.diagonal (fun _ ↦ threeQuarter)

theorem flatHalf_val : flatHalf.1 = (1/2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) := by
  rw [HermitianMat.smul_one_eq_diagonal]
  rfl

theorem flatThreeQuarter_val :
    flatThreeQuarter.1 = (3/4 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) := by
  rw [HermitianMat.smul_one_eq_diagonal]
  rfl

/-- The normalized fully mixed qubit density matrix I/2. -/
noncomputable def mixed : 𝒟 (Fin 2) :=
  ⟨flatHalf.1, flatHalf.2.1, by rw [flatHalf_val, HermitianMat.trace_smul]; norm_num⟩

theorem mixed_trace : mixed.trace = 1 := by
  apply Subtype.ext
  change flatHalf.1.trace = 1
  rw [flatHalf_val, HermitianMat.trace_smul]
  norm_num

theorem mixed_score (A : Observable (Fin 2)) :
    score mixed A = (1/2 : ℝ) * A.1.trace := by
  unfold score
  change ⟪A.1, flatHalf.1⟫_ℝ = _
  rw [flatHalf_val, HermitianMat.inner_smul_right, HermitianMat.inner_one]

/-- Computational basis projector with unit weight. -/
noncomputable def computBasis (i : Fin 2) : Observable (Fin 2) := Observable.single i 1

theorem computBasis_sum : (computBasis 0).1 + (computBasis 1).1 = 1 := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_add, HermitianMat.mat_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [computBasis, Observable.single, HermitianMat.single, Matrix.single_apply]

/-- A complementary basis covers I/2 jointly. -/
theorem complementary_cover :
    mixture computBasis (fun _ ↦ 1/2) = flatHalf.1 := by
  rw [flatHalf_val]
  simp only [mixture, Fin.sum_univ_two, ← smul_add, computBasis_sum]

theorem no_single_complementary_cover (i : Fin 2) :
    ¬ flatHalf.1 ≤ (computBasis i).1 := by
  intro h
  have hscore := HermitianMat.inner_mono'
    (PartialDensityOperator.single (1-i) 1).2.1 h
  have hleft : ⟪flatHalf.1, (PartialDensityOperator.single (1-i) 1).1⟫_ℝ = 1/2 := by
    rw [flatHalf_val, HermitianMat.inner_smul_left, HermitianMat.one_inner]
    simp [PartialDensityOperator.single]
  have hright : ⟪(computBasis i).1, (PartialDensityOperator.single (1-i) 1).1⟫_ℝ = 0 := by
    apply Complex.ofReal_injective
    rw [← Complex.coe_algebraMap, HermitianMat.inner_eq_trace_mul]
    fin_cases i <;>
      norm_num [computBasis, Observable.single, PartialDensityOperator.single, HermitianMat.single,
        Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  rw [hleft, hright] at hscore
  norm_num at hscore

/-- The Z, X, and Y eigenbases; phase rotation of the Hadamard basis yields Y. -/
noncomputable def basisUnitary (j : Fin 3) : 𝐔[Fin 2] :=
  if j = 0 then 1 else if j = 1 then Qubit.H else Qubit.S * Qubit.H

/-- The six rank-one effects of the three complementary Pauli eigenbases. -/
noncomputable def pauliMenu (a : Fin 3 × Fin 2) : Observable (Fin 2) :=
  Observable.conjUnitary (basisUnitary a.1) (computBasis a.2)

theorem pauli_trace (a : Fin 3 × Fin 2) : (pauliMenu a).1.trace = 1 := by
  change ((computBasis a.2).1.conj (basisUnitary a.1).val).trace = 1
  rw [HermitianMat.trace_conj_unitary]
  simp [computBasis, Observable.single]

theorem pauli_pair_sum (j : Fin 3) :
    (pauliMenu (j, 0)).1 + (pauliMenu (j, 1)).1 = 1 := by
  change (computBasis 0).1.conj (basisUnitary j).val +
    (computBasis 1).1.conj (basisUnitary j).val = 1
  rw [← map_add, computBasis_sum, HermitianMat.conj_one_unitary]

theorem pauli_mixture :
    mixture pauliMenu (fun _ ↦ 1/6) = flatHalf.1 := by
  rw [flatHalf_val]
  simp only [mixture, Fintype.sum_prod_type, Fin.sum_univ_two, ← smul_add, pauli_pair_sum,
    Fin.sum_univ_three]
  module

theorem mixed_pauli_best : best pauliMenu mixed = 1/2 := by
  unfold best
  apply Finset.sup'_eq_of_forall
  intro a _
  rw [mixed_score, pauli_trace, mul_one]

theorem mixed_threeQuarter_score : score mixed flatThreeQuarter = 3/4 := by
  rw [mixed_score, flatThreeQuarter_val, HermitianMat.trace_smul]
  norm_num

/-- The fully mixed state forces loss 1/4 after deleting the constant 3I/4 effect. -/
theorem mixed_loss_sharp : score mixed flatThreeQuarter - best pauliMenu mixed = 1/4 := by
  rw [mixed_threeQuarter_score, mixed_pauli_best]
  norm_num

/-- Uniform six-projector witness guarantees that 1/4 is the global worst loss. -/
theorem global_pauli_loss (ρ : 𝒟 (Fin 2)) :
    score ρ flatThreeQuarter ≤ best pauliMenu ρ + (1/4 : ℝ) * (ρ.trace : ℝ) := by
  apply mixture_sound pauliMenu flatThreeQuarter (fun _ ↦ 1/6) (fun _ ↦ by norm_num)
  · norm_num
  · rw [pauli_mixture, flatHalf_val, flatThreeQuarter_val]
    apply le_of_eq
    module

end EffectEnvelope.Examples
