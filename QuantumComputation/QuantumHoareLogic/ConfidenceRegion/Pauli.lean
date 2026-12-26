/-
Copyright 2026 Sven Hardy Benson
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.ConfidenceRegion
public import QuantumComputation.QuantumHoareLogic.EffectEnvelope.Examples

/-! # Six Pauli threshold tests
A common mixed state can meet all six half-score thresholds, but no pure qubit
can. Conversely the pure-state menu deletion test at 3/4 misses a genuine
mixed-state loss of 1/4. These are distinct failures of replacing the convex
state domain by its extreme points.
-/

@[expose] public section

open Operator EffectEnvelope EffectEnvelope.Examples
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace

namespace ConfidenceRegion.Pauli

/-- The positive Z, X and Y projectors in matrix coordinates. -/
theorem pauli_zero_mat (j : Fin 3) :
    (pauliMenu (j, 0)).1.mat =
      if j = 0 then !![1, 0; 0, 0]
      else if j = 1 then !![1/2, 1/2; 1/2, 1/2]
      else !![1/2, -Complex.I/2; Complex.I/2, 1/2] := by
  change ((computBasis 0).1.conj (basisUnitary j).val).mat = _
  rw [HermitianMat.conj_apply_mat]
  fin_cases j <;>
    matrix_expand [basisUnitary, computBasis, Observable.single, HermitianMat.single,
      Qubit.H, Qubit.S, Matrix.single_apply, Matrix.conjTranspose_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem trace_one (ρ : 𝒟 (Fin 2)) (hρ : ρ.trace = 1) :
    ρ.1.trace = 1 := by
  have he := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) hρ
  simpa using he

/-- Complementary measurement scores sum to one on a normalized qubit. -/
theorem pair_score_sum (j : Fin 3) (ρ : 𝒟 (Fin 2)) (hρ : ρ.trace = 1) :
    score ρ (pauliMenu (j, 0)) + score ρ (pauliMenu (j, 1)) = 1 := by
  unfold score
  rw [← HermitianMat.inner_add_left, pauli_pair_sum, HermitianMat.one_inner, trace_one ρ hρ]

private theorem hermitian_entries (ρ : 𝒟 (Fin 2)) :
    (ρ.1.mat 0 0).im = 0 ∧ (ρ.1.mat 1 1).im = 0 ∧
    (ρ.1.mat 1 0).re = (ρ.1.mat 0 1).re ∧
    (ρ.1.mat 1 0).im = -(ρ.1.mat 0 1).im := by
  have h00 := congrArg Complex.im (ρ.1.H.apply 0 0)
  have h11 := congrArg Complex.im (ρ.1.H.apply 1 1)
  have h10re := congrArg Complex.re (ρ.1.H.apply 1 0)
  have h10im := congrArg Complex.im (ρ.1.H.apply 1 0)
  change -(ρ.1.mat 0 0).im = (ρ.1.mat 0 0).im at h00
  change -(ρ.1.mat 1 1).im = (ρ.1.mat 1 1).im at h11
  exact ⟨by linarith, by linarith, h10re.symm, h10im.symm⟩

private theorem trace_entries (ρ : 𝒟 (Fin 2)) (hρ : ρ.trace = 1) :
    (ρ.1.mat 0 0).re + (ρ.1.mat 1 1).re = 1 := by
  have he := trace_one ρ hρ
  simpa [HermitianMat.trace_eq_re_trace, Matrix.trace, Fin.sum_univ_two] using he

/-- The three measured coordinates are the diagonal and the real and imaginary
off-diagonal entries, with the sign fixed by the Y-basis convention. -/
theorem pauli_coordinates (ρ : 𝒟 (Fin 2)) (hρ : ρ.trace = 1) :
    score ρ (pauliMenu (0, 0)) = (ρ.1.mat 0 0).re ∧
    score ρ (pauliMenu (1, 0)) = 1/2 + (ρ.1.mat 0 1).re ∧
    score ρ (pauliMenu (2, 0)) = 1/2 - (ρ.1.mat 0 1).im := by
  obtain ⟨h00, h11, hre, him⟩ := hermitian_entries ρ
  have htr := trace_entries ρ hρ
  constructor
  · rw [score, HermitianMat.inner_eq_re_trace, pauli_zero_mat]
    norm_num [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  constructor
  · rw [score, HermitianMat.inner_eq_re_trace, pauli_zero_mat]
    norm_num [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Complex.add_re,
      Complex.mul_re, Complex.div_re, Complex.div_im, hre, him, h00, h11]
    change (1/2 : ℝ) * (ρ.1.mat 0 0).re + (1/2 : ℝ) * (ρ.1.mat 1 0).re +
      ((1/2 : ℝ) * (ρ.1.mat 0 1).re + (1/2 : ℝ) * (ρ.1.mat 1 1).re) =
      1/2 + (ρ.1.mat 0 1).re
    linarith only [htr, hre]
  · rw [score, HermitianMat.inner_eq_re_trace, pauli_zero_mat]
    norm_num [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Complex.add_re,
      Complex.mul_re, Complex.div_re, Complex.div_im, hre, him, h00, h11]
    change (1/2 : ℝ) * (ρ.1.mat 0 0).re + (1/2 : ℝ) * (ρ.1.mat 1 0).im +
      (-((1/2 : ℝ) * (ρ.1.mat 0 1).im) + (1/2 : ℝ) * (ρ.1.mat 1 1).re) =
      1/2 - (ρ.1.mat 0 1).im
    linarith only [htr, him]

/-- Determinant zero and trace one characterize pure qubit density matrices;
this identity is the corresponding sphere equation in matrix coordinates. -/
theorem pure_sphere (ρ : 𝒟 (Fin 2)) (hρ : ρ.trace = 1) (hdet : ρ.1.mat.det = 0) :
    ((ρ.1.mat 0 0).re - 1/2)^2 + ((ρ.1.mat 0 1).re)^2 +
      ((ρ.1.mat 0 1).im)^2 = 1/4 := by
  obtain ⟨h00, h11, hre, him⟩ := hermitian_entries ρ
  have htr := trace_entries ρ hρ
  have hd := congrArg Complex.re hdet
  rw [Matrix.det_fin_two] at hd
  simp only [Complex.sub_re, Complex.mul_re, h00, h11, hre, him,
    mul_zero, sub_zero, Complex.zero_re] at hd
  have hc : (ρ.1.mat 1 1).re = 1 - (ρ.1.mat 0 0).re := by linarith
  rw [hc] at hd
  nlinarith only [hd]

/-- Mixed feasibility at simultaneous half thresholds is witnessed explicitly. -/
theorem mixed_half_feasible :
    ∃ ρ : 𝒟 (Fin 2), ρ.trace = 1 ∧ ∀ a, (1/2 : ℝ) ≤ score ρ (pauliMenu a) := by
  refine ⟨mixed, mixed_trace, fun a ↦ ?_⟩
  rw [mixed_score, pauli_trace, mul_one]

/-- Consequently every nonnegative scalarization passes the exact spectral test. -/
theorem mixed_half_dual (w : Fin 3 × Fin 2 → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ a, w a * (1/2 : ℝ) ≤ spectralMax (by decide : 0 < 2) (mixture pauliMenu w) :=
  (threshold_feasible_iff (by decide : 0 < 2) pauliMenu (fun _ ↦ 1/2)).mp mixed_half_feasible w hw

/-- No normalized determinant-zero qubit meets all six half thresholds. -/
theorem pure_half_infeasible (ρ : 𝒟 (Fin 2)) (hρ : ρ.trace = 1)
    (hdet : ρ.1.mat.det = 0) :
    ¬ (∀ a, (1/2 : ℝ) ≤ score ρ (pauliMenu a)) := by
  intro h
  have hzero (j : Fin 3) : score ρ (pauliMenu (j,0)) = 1/2 := by
    have h₀ := h (j,0)
    have h₁ := h (j,1)
    have hs := pair_score_sum j ρ hρ
    linarith
  obtain ⟨hz, hx, hy⟩ := pauli_coordinates ρ hρ
  have hZ := hzero 0
  have hX := hzero 1
  have hY := hzero 2
  rw [hz] at hZ
  rw [hx] at hX
  rw [hy] at hY
  have hx0 : (ρ.1.mat 0 1).re = 0 := by linarith
  have hy0 : (ρ.1.mat 0 1).im = 0 := by linarith
  have hs := pure_sphere ρ hρ hdet
  rw [hZ, hx0, hy0] at hs
  norm_num at hs

/-- The pure-state deletion test alone would incorrectly certify deletion of
3I/4 without loss; the mixed-state sharp-loss witness lives in EffectEnvelope.Examples. -/
theorem pure_pauli_test (ρ : 𝒟 (Fin 2)) (hρ : ρ.trace = 1)
    (hdet : ρ.1.mat.det = 0) :
    score ρ flatThreeQuarter ≤ best pauliMenu ρ := by
  have he : score ρ flatThreeQuarter = 3/4 := by
    unfold score
    rw [flatThreeQuarter_val, HermitianMat.inner_smul_left, HermitianMat.one_inner,
      trace_one ρ hρ, mul_one]
  rw [he]
  by_contra! hbest
  have hb (j : Fin 3) (i : Fin 2) : score ρ (pauliMenu (j,i)) < 3/4 :=
    (score_le_best pauliMenu ρ (j,i)).trans_lt hbest
  have hl (j : Fin 3) : 1/4 < score ρ (pauliMenu (j,0)) := by
    have hs := pair_score_sum j ρ hρ
    have hh := hb j 1
    linarith
  obtain ⟨hz, hx, hy⟩ := pauli_coordinates ρ hρ
  have hz₁ := hb 0 0
  have hz₂ := hl 0
  have hx₁ := hb 1 0
  have hx₂ := hl 1
  have hy₁ := hb 2 0
  have hy₂ := hl 2
  rw [hz] at hz₁ hz₂
  rw [hx] at hx₁ hx₂
  rw [hy] at hy₁ hy₂
  have ha2 : ((ρ.1.mat 0 0).re - 1/2)^2 < (1/4 : ℝ)^2 := by
    apply sq_lt_sq' <;> linarith
  have hx2 : ((ρ.1.mat 0 1).re)^2 < (1/4 : ℝ)^2 := by
    apply sq_lt_sq' <;> linarith
  have hy2 : ((ρ.1.mat 0 1).im)^2 < (1/4 : ℝ)^2 := by
    apply sq_lt_sq' <;> linarith
  have hnorm := pure_sphere ρ hρ hdet
  nlinarith only [ha2, hx2, hy2, hnorm]

end ConfidenceRegion.Pauli
