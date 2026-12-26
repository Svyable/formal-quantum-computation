/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.Heterogeneous
public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Examples
public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Examples

/-! # Additive stage error is not multiplicative

Two one-action stages of a rational qubit rotation already falsify
multiplying the retained fractions of additive continuation errors.
All rotations and the rank-one target effect below have exact rational
matrix entries. A difference-of-unitary-conjugates identity supplies the
global first-stage operator bound without an operator-norm black box.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning HorizonPruning.Heterogeneous
open HorizonPruning.TerminalSeparation HorizonPruning.UniversalConversion
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.Heterogeneous.Examples

/-- Real rational rotations are genuine members of the native unitary
group whenever their squared amplitudes sum to one. -/
noncomputable def rotation (c s : ℝ) (h : c*c+s*s=1) : 𝐔[Fin 2] :=
  ⟨!![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hc : (c : ℂ)*(c : ℂ)+(s : ℂ)*(s : ℂ)=1 := by exact_mod_cast h
    have hcs : (s : ℂ)^2+(c : ℂ)^2=1 := by simpa [pow_two, add_comm] using hc
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hc] <;>
        first | exact hcs | ring⟩

/-- Conjugation of a real rotation transposes its off-diagonal signs. -/
theorem rotation_adj (c s : ℝ) (h : c*c+s*s=1) :
    (rotation c s h).valᴴ = !![(c : ℂ),(s : ℂ);-(s : ℂ),(c : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation, Matrix.conjTranspose_apply]

/-- The actual retained rational rotation. -/
noncomputable def U : 𝐔[Fin 2] := rotation (24/25) (7/25) (by norm_num)
/-- First auxiliary unitary for the difference-of-conjugates certificate. -/
noncomputable def V : 𝐔[Fin 2] := rotation (4/5) (-3/5) (by norm_num)
/-- Second auxiliary unitary for the same certificate. -/
noncomputable def W : 𝐔[Fin 2] := rotation (3/5) (4/5) (by norm_num)

/-- Actual one-step retained quantum program. -/
noncomputable def rotationProgram : QProg Empty 2 := .qAssign U

/-- Exact difference-of-conjugates identity, for every terminal effect.
Both auxiliary pullbacks are genuine effects between zero and identity. -/
theorem effect_identity (Θ : CQAssertion (Store Empty) 2) (σ : Store Empty) :
    (Θ σ).1 - (wp rotationProgram Θ σ).1 =
      (7/25 : ℝ) • ((wp (.qAssign V) Θ σ).1 - (wp (.qAssign W) Θ σ).1) := by
  apply HermitianMat.ext
  simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, rotationProgram,
    wp_qAssign, CQAssertion.qAssign_apply_mat]
  simp only [U, V, W, rotation_adj]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;> ring

/-- True uniform operator loss bound for one stage, derived from the
exact identity rather than assuming a norm estimate. -/
theorem rotation_step_bound (Θ : CQAssertion (Store Empty) 2) (σ : Store Empty) :
    (Θ σ).1 ≤ (wp rotationProgram Θ σ).1 + (7/25 : ℝ) • 1 := by
  have hd : (Θ σ).1 - (wp rotationProgram Θ σ).1 ≤ (7/25 : ℝ) • 1 := by
    rw [effect_identity]
    apply smul_le_smul_of_nonneg_left _ (by norm_num)
    exact (sub_le_self _ (wp (.qAssign W) Θ σ).2.1).trans (wp (.qAssign V) Θ σ).2.2
  simpa [add_comm] using (sub_le_iff_le_add.mp hd)

/-- One retained action, with a verified continuation-wise tolerance
7/25, and the original is the actual skip program. -/
noncomputable def rotationStage : Stage Empty 2 Unit where
  original := .skip
  retained := fun _ ↦ rotationProgram
  tolerance := 7/25
  nonneg := by norm_num
  uniform Θ := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun σ ↦ ?_⟩
    simpa [mixture, wp_skip] using rotation_step_bound Θ σ

/-- The two exact row matrices whose Gram matrices sum to 1250 I. -/
noncomputable def rowB : Matrix (Fin 2) (Fin 2) ℂ := !![31,-17;0,0]
/-- Matching row for the positive complement. -/
noncomputable def rowC : Matrix (Fin 2) (Fin 2) ℂ := !![17,31;0,0]

/-- Positive rank-one target matrix, constructed as a scaled Gram matrix. -/
noncomputable def targetPos : HermitianMat (Fin 2) ℂ :=
  (1/1250 : ℝ) • (1 : HermitianMat (Fin 2) ℂ).conj rowBᴴ

/-- Positive complement, to establish the actual effect upper bound. -/
noncomputable def targetComp : HermitianMat (Fin 2) ℂ :=
  (1/1250 : ℝ) • (1 : HermitianMat (Fin 2) ℂ).conj rowCᴴ

theorem targetPos_mat : targetPos.mat = !![961/1250,-527/1250;-527/1250,289/1250] := by
  rw [targetPos, HermitianMat.mat_smul, HermitianMat.conj_apply_mat,
    Matrix.conjTranspose_conjTranspose, HermitianMat.mat_one]
  matrix_expand [rowB, Matrix.conjTranspose_apply, Matrix.smul_apply, Fin.sum_univ_two]

theorem targetComp_mat : targetComp.mat = !![289/1250,527/1250;527/1250,961/1250] := by
  rw [targetComp, HermitianMat.mat_smul, HermitianMat.conj_apply_mat,
    Matrix.conjTranspose_conjTranspose, HermitianMat.mat_one]
  matrix_expand [rowC, Matrix.conjTranspose_apply, Matrix.smul_apply, Fin.sum_univ_two]

theorem targetPos_nonneg : 0 ≤ targetPos := by
  unfold targetPos
  exact smul_nonneg (by norm_num) ((1 : HermitianMat (Fin 2) ℂ).conj_nonneg' rowBᴴ zero_le_one)

theorem targetComp_nonneg : 0 ≤ targetComp := by
  unfold targetComp
  exact smul_nonneg (by norm_num) ((1 : HermitianMat (Fin 2) ℂ).conj_nonneg' rowCᴴ zero_le_one)

theorem target_sum : targetPos + targetComp = 1 := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_add, HermitianMat.mat_one, targetPos_mat, targetComp_mat]
  matrix_expand []

/-- Actual normalized target effect, with both PSD bounds justified. -/
noncomputable def targetEffect : Observable (Fin 2) :=
  ⟨targetPos, targetPos_nonneg, by
    rw [← target_sum]
    exact le_add_of_nonneg_right targetComp_nonneg⟩

/-- Terminal assertion is the same target at every store. -/
noncomputable def terminal : CQAssertion (Store Empty) 2 := fun _ ↦ targetEffect

/-- Genuine unit-trace computational basis input. -/
noncomputable def initial : CQState (Store Empty) 2 :=
  pointState InformationEnvelope.Examples.emptyStore (PartialDensityOperator.single 0 1)

theorem initial_trace : initial.trace = 1 := by
  simp [initial, trace_pointState, PartialDensityOperator.trace_single]

theorem original_score :
    expect initial (wp (.qSeq .skip .skip : QProg Empty 2) terminal) = 961/1250 := by
  rw [initial, expect_pointState, wp_qSeq, wp_skip, wp_skip, score, HermitianMat.inner_eq_re_trace]
  change (targetPos.mat * (PartialDensityOperator.single 0 1 : 𝒟 (Fin 2)).1.mat).trace.re = _
  rw [targetPos_mat]
  norm_num [PartialDensityOperator.single, HermitianMat.single, Matrix.trace, Matrix.mul_apply,
    Matrix.single_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Actual two-repetition pullback; the two diagonal values are
exchanged and the off-diagonal entry retains its sign. -/
theorem twice_mat (σ : Store Empty) :
    (wp (.qSeq rotationProgram rotationProgram) terminal σ).1.mat =
      !![289/1250,-527/1250;-527/1250,961/1250] := by
  rw [wp_qSeq, rotationProgram, wp_qAssign, CQAssertion.qAssign_apply_mat, wp_qAssign,
    CQAssertion.qAssign_apply_mat]
  change U.valᴴ * (U.valᴴ * targetPos.mat * U.val) * U.val = _
  rw [targetPos_mat]
  simp only [U, rotation_adj]
  matrix_expand [rotation, Fin.sum_univ_two]

theorem twice_score :
    expect initial (wp (.qSeq rotationProgram rotationProgram) terminal) = 289/1250 := by
  rw [initial, expect_pointState, score, HermitianMat.inner_eq_re_trace, twice_mat]
  norm_num [PartialDensityOperator.single, HermitianMat.single, Matrix.trace, Matrix.mul_apply,
    Matrix.single_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- A genuine two-stage one-action falsifier of the multiplicative
formula for additive local tolerances: exact loss 336/625 exceeds
the proposed tariff 301/625. -/
theorem product_counterexample :
    expect initial (wp (.qSeq .skip .skip : QProg Empty 2) terminal) -
      expect initial (wp (.qSeq rotationProgram rotationProgram) terminal) = 336/625 ∧
    (336/625 : ℝ) > 1-(1-7/25)*(1-7/25) := by
  rw [original_score, twice_score]
  norm_num

/-- The general two-stage API actually rejects the invalid universal
multiplicative target: even arbitrary laws on the one-element path
menu cannot attain it. -/
theorem multiplicative_witness_impossible :
    ¬ ∃ w : Unit × Unit → ℝ, w ∈ weights (Unit × Unit) ∧
      UniversalWitness (pairProgram rotationStage rotationStage)
        (.qSeq rotationStage.original rotationStage.original) w
        (1-(1-rotationStage.tolerance)*(1-rotationStage.tolerance)) := by
  rintro ⟨w, hw, h⟩
  have hh := weighted_loss (fun p ↦ wp (pairProgram rotationStage rotationStage p) terminal)
    (wp (.qSeq rotationStage.original rotationStage.original) terminal)
    w hw.1 hw.2 _ (h terminal) initial
  change expect initial (wp (.qSeq .skip .skip : QProg Empty 2) terminal) ≤
    (∑ p, w p * expect initial (wp (.qSeq rotationProgram rotationProgram) terminal)) +
      (1-(1-7/25)*(1-7/25)) * (initial.trace : ℝ) at hh
  rw [original_score, twice_score, ← Finset.sum_mul, hw.2, one_mul, initial_trace] at hh
  norm_num at hh

open HorizonPruning.Randomized.Examples HorizonPruning.Examples

/-- Real distinct-menu consumer: a two-guard stage followed by the
one-action scalar Kraus stage, using the same heterogeneous theorem. -/
theorem distinct_menu_client (r : unitInterval) :
    UniversalWitness (pairProgram guardedStage (scalarStage r))
      (.qSeq guardedStage.original (scalarStage r).original) uniformLaw
      (tariff 2 (min 1 (1/2 + (1-survive r)))) := by
  simpa [guardedStage, scalarStage] using pair_uniform_tariff guardedStage (scalarStage r)

end HorizonPruning.Heterogeneous.Examples
