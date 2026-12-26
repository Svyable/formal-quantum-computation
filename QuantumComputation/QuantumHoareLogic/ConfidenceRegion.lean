/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy at https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import QuantumComputation.QuantumHoareLogic.EffectEnvelope.Converse

/-! # Confidence-region duality for quantum effects
A threshold vector is jointly feasible precisely when every nonnegative linear
scalarization is below the largest eigenvalue of its weighted effect operator.
Feasibility refers to one density matrix, not to simultaneous measurement.
-/

@[expose] public section

open Operator EffectEnvelope
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace

namespace ConfidenceRegion

variable {d : ℕ}

/-- The expectation upper endpoint is exactly the Loewner scalar cap. -/
theorem normalized_cap_iff (B : HermitianMat (Fin d) ℂ) (t : ℝ) :
    (∀ ρ : 𝒟 (Fin d), ρ.trace = 1 → ⟪B, ρ.1⟫_ℝ ≤ t) ↔
      B ≤ t • (1 : HermitianMat (Fin d) ℂ) := by
  constructor
  · intro h
    apply sub_nonneg.mp
    apply nonneg_of_normalized_tests
    intro ρ hr
    have htrace : ρ.1.trace = 1 := by
      have hh := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) hr
      simpa using hh
    rw [HermitianMat.inner_sub_right, HermitianMat.inner_smul_left,
      HermitianMat.one_inner, htrace, mul_one]
    exact sub_nonneg.mpr (h ρ hr)
  · intro h ρ hr
    have htrace : ρ.1.trace = 1 := by
      have hh := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) hr
      simpa using hh
    have hh := HermitianMat.inner_mono' ρ.2.1 h
    rw [HermitianMat.inner_smul_left, HermitianMat.one_inner, htrace, mul_one] at hh
    exact hh

private theorem univ_ne (hd : 0 < d) : (Finset.univ : Finset (Fin d)).Nonempty :=
  ⟨⟨0, hd⟩, Finset.mem_univ _⟩

/-- The largest actual Hermitian eigenvalue; dimension zero is excluded. -/
noncomputable def spectralMax (hd : 0 < d) (B : HermitianMat (Fin d) ℂ) : ℝ :=
  Finset.univ.sup' (univ_ne hd) B.H.eigenvalues

theorem spectralMax_le_iff (hd : 0 < d) (B : HermitianMat (Fin d) ℂ) (t : ℝ) :
    spectralMax hd B ≤ t ↔ B ≤ t • (1 : HermitianMat (Fin d) ℂ) := by
  constructor
  · intro h
    apply HermitianMat.eigenvalues_le_imp_le_smul_one
    intro i
    exact (Finset.le_sup' B.H.eigenvalues (Finset.mem_univ i)).trans h
  · intro h
    unfold spectralMax
    apply Finset.sup'_le
    intro i _
    exact HermitianMat.le_smul_one_imp_eigenvalues_le B t h i

theorem spectral_upper (hd : 0 < d) (B : HermitianMat (Fin d) ℂ)
    (ρ : 𝒟 (Fin d)) (hρ : ρ.trace = 1) :
    ⟪B, ρ.1⟫_ℝ ≤ spectralMax hd B :=
  (normalized_cap_iff B _).mpr ((spectralMax_le_iff hd B _).mp le_rfl) ρ hρ

/-- The largest eigenvalue is attained by some normalized density matrix.
The proof uses compactness and exact PSD self-duality, rather than a second
eigenvector normalization argument. -/
theorem spectral_attained (hd : 0 < d) (B : HermitianMat (Fin d) ℂ) :
    ∃ ρ : 𝒟 (Fin d), ρ.trace = 1 ∧ ⟪B, ρ.1⟫_ℝ = spectralMax hd B := by
  obtain ⟨b, hb, hmax⟩ := (densitySet_compact d).exists_isMaxOn
    (densitySet_nonempty hd) (HermitianMat.inner_bilinForm_Continuous B).continuousOn
  let σ : 𝒟 (Fin d) := ⟨b, hb.1, hb.2.le⟩
  have hs : σ.trace = 1 := by
    apply Subtype.ext
    exact hb.2
  refine ⟨σ, hs, le_antisymm (spectral_upper hd B σ hs) ?_⟩
  apply (spectralMax_le_iff hd B _).mpr
  apply (normalized_cap_iff B _).mp
  intro ρ hρ
  have htrace : ρ.1.trace = 1 := by
    have he := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) hρ
    simpa using he
  exact hmax (show ρ.1 ∈ densitySet d from ⟨ρ.2.1, htrace⟩)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Weighted effects are not required to sum to a measurement, nor to
commute. These are linear witnesses on the state feasibility set. -/
omit [Nonempty ι] in
theorem weighted_expectation (A : ι → Observable (Fin d)) (w : ι → ℝ)
    (ρ : 𝒟 (Fin d)) :
    ⟪mixture A w, ρ.1⟫_ℝ = ∑ i, w i * score ρ (A i) := by
  simp [mixture, score, sum_inner, HermitianMat.inner_smul_left]

/-- Exact nonnegative scalarization criterion for a common mixed state.
A single state is shared among all inequalities; the witnesses for the dual
test may depend on the scalarization. -/
theorem threshold_feasible_iff (hd : 0 < d) (A : ι → Observable (Fin d))
    (θ : ι → ℝ) :
    (∃ ρ : 𝒟 (Fin d), ρ.trace = 1 ∧ ∀ i, θ i ≤ score ρ (A i)) ↔
      ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
        ∑ i, w i * θ i ≤ spectralMax hd (mixture A w) := by
  constructor
  · rintro ⟨ρ, hρ, hθ⟩ w hw
    calc
      ∑ i, w i * θ i ≤ ∑ i, w i * score ρ (A i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hθ i) (hw i)
      _ = ⟪mixture A w, ρ.1⟫_ℝ := (weighted_expectation A w ρ).symm
      _ ≤ _ := spectral_upper hd _ ρ hρ
  · intro h
    classical
    let X := densitySet d
    let Y := weights ι
    let f : HermitianMat (Fin d) ℂ → (ι → ℝ) → ℝ :=
      fun ρ w ↦ ∑ i, w i * (θ i - ⟪(A i).1, ρ⟫_ℝ)
    have cx : Convex ℝ X := densitySet_convex d
    have cy : Convex ℝ Y := weights_convex
    have yn : Y.Nonempty := ⟨Pi.single (Classical.choice ‹Nonempty ι›) 1, weights_single _⟩
    have cρ (w : ι → ℝ) : Continuous (fun ρ ↦ f ρ w) := by
      unfold f
      apply continuous_finsetSum
      intro i _
      exact continuous_const.mul
        (continuous_const.sub (HermitianMat.inner_bilinForm_Continuous (A i).1))
    have cw (ρ : HermitianMat (Fin d) ℂ) : Continuous (f ρ) := by
      unfold f
      fun_prop
    have cv (w : ι → ℝ) : ConvexOn ℝ X (fun ρ ↦ f ρ w) := by
      refine ⟨cx, ?_⟩
      intro x _ y _ a b _ _ hab
      apply le_of_eq
      simp only [f, HermitianMat.inner_add_right, HermitianMat.inner_smul_right, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hb : b = 1 - a := by linarith
      rw [hb]
      ring
    have cc (ρ : HermitianMat (Fin d) ℂ) : ConcaveOn ℝ Y (f ρ) := by
      refine ⟨cy, ?_⟩
      intro x _ y _ a b _ _ _
      apply le_of_eq
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    obtain ⟨ρ, hρ, w, hw, hs⟩ := Sion.exists_isSaddlePointOn
      (densitySet_nonempty hd) cx (densitySet_compact d)
      (fun w _ ↦ (cρ w).continuousOn.lowerSemicontinuousOn)
      (fun w _ ↦ (cv w).quasiconvexOn)
      cy yn weights_compact
      (fun ρ _ ↦ (cw ρ).continuousOn.upperSemicontinuousOn)
      (fun ρ _ ↦ (cc ρ).quasiconcaveOn)
    obtain ⟨σ, hσ, hmax⟩ := spectral_attained hd (mixture A w)
    have hσX : σ.1 ∈ X := by
      refine ⟨σ.2.1, ?_⟩
      have he := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) hσ
      simpa using he
    have hdeficit : f σ.1 w ≤ 0 := by
      have hineq := h w hw.1
      rw [← hmax, weighted_expectation] at hineq
      simp only [f, mul_sub, Finset.sum_sub_distrib]
      exact sub_nonpos.mpr hineq
    let ρ' : 𝒟 (Fin d) := ⟨ρ, hρ.1, hρ.2.le⟩
    refine ⟨ρ', ?_, ?_⟩
    · apply Subtype.ext
      exact hρ.2
    · intro i
      have hh := (hs σ.1 hσX (Pi.single i 1) (weights_single i)).trans hdeficit
      have heq : f ρ (Pi.single i 1) = θ i - score ρ' (A i) := by
        simp [f, Pi.single_apply, score, ρ', Finset.sum_ite_eq']
      rw [heq] at hh
      linarith

end ConfidenceRegion
