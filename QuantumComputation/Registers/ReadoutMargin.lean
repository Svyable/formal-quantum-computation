/-
Copyright 2026 Sven Hardy Benson

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import QuantumComputation.Registers.Measurement
public import QuantumComputation.Maths.PartialDensityOperator
public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Mixed.TraceDistance

/-!
# Trace-distance certificates for measurement readout

The readout-margin mechanism in Svyable/frontier-lab (Margin.lean and
Original.lean) is here applied to actual quantum measurement probabilities.
The trace-distance bound is the classical measurement contraction theorem:
split a traceless Hermitian difference into nonnegative parts of equal
trace, apply the measurement to each part, and keep the exact mass budget.
No premise about AI logits, physical noise models, or observed error rates.
-/

@[expose] public section

noncomputable section
open BigOperators Operator
open scoped Matrix MatrixOrder ComplexOrder RealInnerProductSpace

namespace QuantumReadout

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The positive and negative parts of the difference of normalized
mixed states each have trace equal to the trace distance. -/
theorem traceDistance_split (ρ σ : MState d) :
    ∃ P N : HermitianMat d ℂ, 0 ≤ P ∧ 0 ≤ N ∧
      ρ.M - σ.M = P - N ∧
      P.trace = TrDistance ρ σ ∧ N.trace = TrDistance ρ σ := by
  let A := ρ.M - σ.M
  let P := A.cfc (fun x : ℝ => max x 0)
  let N := A.cfc (fun x : ℝ => max (-x) 0)
  have hP : 0 ≤ P := (HermitianMat.cfc_nonneg_iff A _).mpr (fun _ => le_max_right _ _)
  have hN : 0 ≤ N := (HermitianMat.cfc_nonneg_iff A _).mpr (fun _ => le_max_right _ _)
  have hfun : (fun x : ℝ => max x 0 - max (-x) 0) = id := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hx' : x ≤ 0 := le_of_not_ge hx
      simp [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx')]
  have hA : A = P - N := by
    calc
      A = A.cfc id := (HermitianMat.cfc_id A).symm
      _ = A.cfc (fun x : ℝ => max x 0 - max (-x) 0) := by rw [hfun]
      _ = P - N := HermitianMat.cfc_sub_apply A _ _
  have hzero : A.trace = 0 := by simp [A, HermitianMat.trace_sub]
  have heq : P.trace = N.trace := by
    have h := congrArg HermitianMat.trace hA
    rw [hzero, HermitianMat.trace_sub] at h
    linarith
  have hd : TrDistance ρ σ = (1 / 2 : ℝ) * ∑ j, |A.H.eigenvalues j| := by
    unfold TrDistance
    change (1 / 2 : ℝ) * A.mat.traceNorm = _
    rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H]
    rfl
  have hsum : P.trace + N.trace = 2 * TrDistance ρ σ := by
    unfold P N
    rw [HermitianMat.trace_cfc_eq, HermitianMat.trace_cfc_eq, hd, ← Finset.sum_add_distrib]
    have hpoint (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
      by_cases hx : 0 ≤ x
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]
      · have hx' : x ≤ 0 := le_of_not_ge hx
        simp [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), abs_of_nonpos hx']
    simp_rw [hpoint]
    ring
  exact ⟨P, N, hP, hN, hA, by linarith, by linarith⟩

variable {X : Type*} [Fintype X]

private theorem povm_effect_le_one (Λ : POVM X d) (x : X) : Λ.mats x ≤ 1 := by
  classical
  rw [← Λ.normalized]
  exact Finset.single_le_sum (fun y _ => Λ.nonneg y) (Finset.mem_univ x)

/-- Each POVM outcome probability moves by at most the input trace
distance. This uses actual POVM probabilities, not assumed scores. -/
theorem povm_coordinate_le (Λ : POVM X d) (ρ σ : MState d) (x : X) :
    |((Λ.measure ρ x : Prob) : ℝ) - ((Λ.measure σ x : Prob) : ℝ)| ≤ TrDistance ρ σ := by
  obtain ⟨P, N, hP, hN, hA, hPt, hNt⟩ := traceDistance_split ρ σ
  change |⟪Λ.mats x, ρ.M⟫ - ⟪Λ.mats x, σ.M⟫| ≤ _
  rw [← HermitianMat.inner_sub_left, hA, HermitianMat.inner_sub_left]
  have hp0 := HermitianMat.inner_ge_zero (Λ.nonneg x) hP
  have hn0 := HermitianMat.inner_ge_zero (Λ.nonneg x) hN
  have hp : ⟪Λ.mats x, P⟫ ≤ P.trace := by
    rw [← HermitianMat.one_inner]
    exact HermitianMat.inner_mono' hP (povm_effect_le_one Λ x)
  have hn : ⟪Λ.mats x, N⟫ ≤ N.trace := by
    rw [← HermitianMat.one_inner]
    exact HermitianMat.inner_mono' hN (povm_effect_le_one Λ x)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The sum of absolute probability errors is bounded by twice trace
distance; all outcomes share the same positive/negative mass budget. -/
theorem povm_l1_le (Λ : POVM X d) (ρ σ : MState d) :
    (∑ x, |((Λ.measure ρ x : Prob) : ℝ) - ((Λ.measure σ x : Prob) : ℝ)|) ≤
      2 * TrDistance ρ σ := by
  obtain ⟨P, N, hP, hN, hA, hPt, hNt⟩ := traceDistance_split ρ σ
  have hp (x : X) :
      |((Λ.measure ρ x : Prob) : ℝ) - ((Λ.measure σ x : Prob) : ℝ)| ≤
        ⟪Λ.mats x, P⟫ + ⟪Λ.mats x, N⟫ := by
    change |⟪Λ.mats x, ρ.M⟫ - ⟪Λ.mats x, σ.M⟫| ≤ _
    rw [← HermitianMat.inner_sub_left, hA, HermitianMat.inner_sub_left]
    have hp0 := HermitianMat.inner_ge_zero (Λ.nonneg x) hP
    have hn0 := HermitianMat.inner_ge_zero (Λ.nonneg x) hN
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum (A : HermitianMat d ℂ) : ∑ x, ⟪Λ.mats x, A⟫ = A.trace := by
    rw [← sum_inner, Λ.normalized, HermitianMat.one_inner]
  calc
    _ ≤ ∑ x, (⟪Λ.mats x, P⟫ + ⟪Λ.mats x, N⟫) :=
      Finset.sum_le_sum fun x _ => hp x
    _ = 2 * TrDistance ρ σ := by
      rw [Finset.sum_add_distrib, hsum, hsum, hPt, hNt]
      ring

/-- Classical total variation for the pinned finite probability API. -/
def readoutTV (p q : ProbDistribution X) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |(p x : ℝ) - (q x : ℝ)|

theorem povm_tv_le (Λ : POVM X d) (ρ σ : MState d) :
    readoutTV (Λ.measure ρ) (Λ.measure σ) ≤ TrDistance ρ σ := by
  unfold readoutTV
  linarith [povm_l1_le Λ ρ σ]

/-- A certified strict margin survives every change of normalized
quantum state inside the given trace-distance radius. -/
theorem povm_winner_stable (Λ : POVM X d) (ρ σ : MState d) (winner : X)
    (δ : ℝ) (hd : TrDistance ρ σ ≤ δ)
    (hgap : ∀ j, j ≠ winner → (Λ.measure ρ j : ℝ) + 2 * δ < (Λ.measure ρ winner : ℝ)) :
    ∀ j, j ≠ winner → (Λ.measure σ j : ℝ) < (Λ.measure σ winner : ℝ) := by
  intro j hj
  have hw := abs_le.mp ((povm_coordinate_le Λ ρ σ winner).trans hd)
  have hl := abs_le.mp ((povm_coordinate_le Λ ρ σ j).trans hd)
  linarith [hw.1, hw.2, hl.1, hl.2, hgap j hj]

section Kraus

variable {n i : ℕ}

/-- The POVM of the pinned DeepMind complete Kraus measurement. -/
def krausPOVM (M : CompleteMeasurement n i) : POVM (Fin i) (Fin n) where
  mats o := (1 : HermitianMat (Fin n) ℂ).conj (M.1 o)ᴴ
  nonneg o := HermitianMat.conj_nonneg (M.1 o)ᴴ (by simp : 0 ≤ (1 : HermitianMat (Fin n) ℂ))
  normalized := M.sum_conj_one

/-- Actual branch probability in the DeepMind measurement model. -/
def krausReadout (M : CompleteMeasurement n i) (ρ : MState (Fin n)) (o : Fin i) : ℝ :=
  (ρ.M.conj (M.1 o)).trace

theorem kraus_measure_eq_readout (M : CompleteMeasurement n i) (ρ : MState (Fin n))
    (o : Fin i) :
    ((krausPOVM M).measure ρ o : ℝ) = krausReadout M ρ o := by
  change ⟪(1 : HermitianMat (Fin n) ℂ).conj (M.1 o)ᴴ, ρ.M⟫ =
    (ρ.M.conj (M.1 o)).trace
  rw [← HermitianMat.inner_one (ρ.M.conj (M.1 o)), HermitianMat.inner_conj_left,
    HermitianMat.inner_comm]
  simp only [Matrix.conjTranspose_conjTranspose]

/-- The same probability is the trace of the partial-density branch
used by the project's classical-quantum operational semantics. -/
theorem kraus_readout_eq_branch_trace (M : CompleteMeasurement n i) (ρ : MState (Fin n))
    (o : Fin i) :
    krausReadout M ρ o =
      (PartialDensityOperator.trace (PartialDensityOperator.conj (M.1 o)
        (M.toMeasurement.le_one o) ⟨ρ.M, ρ.nonneg, ρ.tr.le⟩) : ℝ) := rfl

theorem kraus_coordinate_le (M : CompleteMeasurement n i) (ρ σ : MState (Fin n))
    (o : Fin i) : |krausReadout M ρ o - krausReadout M σ o| ≤ TrDistance ρ σ := by
  simpa only [kraus_measure_eq_readout] using povm_coordinate_le (krausPOVM M) ρ σ o

theorem kraus_tv_le (M : CompleteMeasurement n i) (ρ σ : MState (Fin n)) :
    (1 / 2 : ℝ) * ∑ o, |krausReadout M ρ o - krausReadout M σ o| ≤ TrDistance ρ σ := by
  simpa only [readoutTV, kraus_measure_eq_readout] using povm_tv_le (krausPOVM M) ρ σ

theorem kraus_winner_stable (M : CompleteMeasurement n i) (ρ σ : MState (Fin n))
    (winner : Fin i) (δ : ℝ) (hd : TrDistance ρ σ ≤ δ)
    (hgap : ∀ j, j ≠ winner → krausReadout M ρ j + 2 * δ < krausReadout M ρ winner) :
    ∀ j, j ≠ winner → krausReadout M σ j < krausReadout M σ winner := by
  have h := povm_winner_stable (krausPOVM M) ρ σ winner δ hd
    (by simpa only [kraus_measure_eq_readout] using hgap)
  simpa only [kraus_measure_eq_readout] using h

/-- In the actual computational-basis measurement, a diagonal
mixed state returns the associated classical probability. -/
theorem comp_readout_classical (p : ProbDistribution (Fin n)) (o : Fin n) :
    krausReadout compCompleteMeasurement (MState.ofClassical p) o = (p o : ℝ) := by
  unfold krausReadout
  rw [HermitianMat.trace_eq_re_trace, HermitianMat.conj_apply_mat,
    MState.coe_ofClassical, HermitianMat.diagonal_mat]
  change Complex.re (Matrix.trace (compProj o * Matrix.diagonal (fun j => ((p j : ℝ) : ℂ)) *
    (compProj o)ᴴ)) = _
  rw [compProj_conjTranspose, compProj_mul_mul]
  simp [compProj]


/-- Direct consumer on a selected register's existing measurement,
without replacing its wire or outcome indexing. -/
theorem register_winner_stable {n k : ℕ} (r : QRegister k n)
    (ρ σ : MState (Fin (2 ^ n))) (winner : Fin (2 ^ k)) (δ : ℝ)
    (hd : TrDistance ρ σ ≤ δ)
    (hgap : ∀ j, j ≠ winner →
      krausReadout r.computationalBasisMeasurement ρ j + 2 * δ <
        krausReadout r.computationalBasisMeasurement ρ winner) :
    ∀ j, j ≠ winner → krausReadout r.computationalBasisMeasurement σ j <
      krausReadout r.computationalBasisMeasurement σ winner :=
  kraus_winner_stable r.computationalBasisMeasurement ρ σ winner δ hd hgap

end Kraus

section CoinControls

/-- A diagonal mixed qubit state with probability `p` on the zero outcome. -/
def coinState (p : Prob) : MState (Fin 2) := MState.ofClassical (ProbDistribution.coin p)

theorem coin_readout_zero (p : Prob) :
    krausReadout compCompleteMeasurement (coinState p) 0 = (p : ℝ) := by
  simp [coinState, comp_readout_classical]

theorem coin_readout_one (p : Prob) :
    krausReadout compCompleteMeasurement (coinState p) 1 = 1 - (p : ℝ) := by
  simp [coinState, comp_readout_classical, Prob.coe_one_minus]

private theorem compProj_traceNorm_one (o : Fin 2) :
    (compProj o).traceNorm = 1 := by
  have hp := Matrix.PosSemidef.traceNorm_eq_trace
    (Matrix.nonneg_iff_posSemidef.mp (compProj_nonneg o))
  have h1 : ((compProj o).traceNorm : ℂ) = 1 := by simpa [compProj] using hp
  exact_mod_cast h1

/-- The trace-distance bound is attained on diagonal qubit states. -/
theorem coin_traceDistance (p q : Prob) :
    TrDistance (coinState p) (coinState q) = |(p : ℝ) - (q : ℝ)| := by
  have hlo := kraus_coordinate_le compCompleteMeasurement (coinState p) (coinState q) 0
  rw [coin_readout_zero, coin_readout_zero] at hlo
  have hA : (coinState p).m - (coinState q).m =
      (((p : ℝ) - (q : ℝ) : ℝ) : ℂ) • compProj (0 : Fin 2) +
      (((q : ℝ) - (p : ℝ) : ℝ) : ℂ) • compProj (1 : Fin 2) := by
    unfold coinState MState.m
    rw [MState.coe_ofClassical, MState.coe_ofClassical,
      HermitianMat.diagonal_mat, HermitianMat.diagonal_mat]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [compProj_apply, Prob.coe_one_minus]
  have htri := Matrix.traceNorm_add_le
      ((((p : ℝ) - (q : ℝ) : ℝ) : ℂ) • compProj (0 : Fin 2))
      ((((q : ℝ) - (p : ℝ) : ℝ) : ℂ) • compProj (1 : Fin 2))
  rw [← hA, Matrix.traceNorm_smul, Matrix.traceNorm_smul,
    compProj_traceNorm_one, compProj_traceNorm_one] at htri
  simp only [Complex.norm_real, Real.norm_eq_abs, mul_one, abs_sub_comm (q : ℝ) (p : ℝ)] at htri
  refine le_antisymm ?_ hlo
  unfold TrDistance
  linarith

/-- A biased coin favoring the zero outcome, used in the sharpness tests. -/
def threeQuarter : Prob := ⟨3 / 4, by norm_num⟩
/-- An unbiased coin giving the tie at the critical readout gap. -/
def halfCoin : Prob := ⟨1 / 2, by norm_num⟩
/-- A biased coin favoring the one outcome, used in the reversal test. -/
def quarterCoin : Prob := ⟨1 / 4, by norm_num⟩

/-- Equality at 2δ can destroy uniqueness, even for actual qubit states. -/
theorem boundary_tie :
    TrDistance (coinState threeQuarter) (coinState halfCoin) = 1 / 4 ∧
    krausReadout compCompleteMeasurement (coinState threeQuarter) 1 + 2 * (1 / 4 : ℝ) =
      krausReadout compCompleteMeasurement (coinState threeQuarter) 0 ∧
    krausReadout compCompleteMeasurement (coinState halfCoin) 0 =
      krausReadout compCompleteMeasurement (coinState halfCoin) 1 := by
  norm_num [coin_traceDistance, coin_readout_zero, coin_readout_one, threeQuarter, halfCoin]

/-- Below the threshold the actual most likely outcome can reverse. -/
theorem strict_reversal :
    TrDistance (coinState threeQuarter) (coinState quarterCoin) = 1 / 2 ∧
    krausReadout compCompleteMeasurement (coinState threeQuarter) 1 <
      krausReadout compCompleteMeasurement (coinState threeQuarter) 0 ∧
    krausReadout compCompleteMeasurement (coinState quarterCoin) 0 <
      krausReadout compCompleteMeasurement (coinState quarterCoin) 1 := by
  norm_num [coin_traceDistance, coin_readout_zero, coin_readout_one, threeQuarter, quarterCoin]

end CoinControls
end QuantumReadout
