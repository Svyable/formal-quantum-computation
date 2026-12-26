/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy at https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import QuantumComputation.Maths.Observable
public import QuantumComputation.Maths.PartialDensityOperator
public import QuantumInfo.ForMathlib.HermitianMat.Proj
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Convex.StdSimplex

/-! # Effect envelopes and certified deletion
A witness is one probability mixture of retained effects dominating the deleted effect
up to a scalar identity shift. The bound charges only the actual input trace.
-/

@[expose] public section

open Operator
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace

namespace EffectEnvelope

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Expected score of an actual quantum effect on a partial density operator. -/
noncomputable def score (ρ : 𝒟 (Fin d)) (A : Observable (Fin d)) : ℝ :=
  ⟪A.1, ρ.1⟫_ℝ

/-- Value of the menu, with one action chosen before the outcome. -/
noncomputable def best (A : ι → Observable (Fin d)) (ρ : 𝒟 (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ score ρ (A i))

theorem score_le_best (A : ι → Observable (Fin d)) (ρ : 𝒟 (Fin d)) (i : ι) :
    score ρ (A i) ≤ best A ρ := by
  exact Finset.le_sup' (fun i ↦ score ρ (A i)) (Finset.mem_univ i)

/-- The matrix supplied by the certificate. -/
noncomputable def mixture (A : ι → Observable (Fin d)) (w : ι → ℝ) :
    HermitianMat (Fin d) ℂ := ∑ i, w i • (A i).1

/-- A single PSD domination witness bounds every input, including trace-deficient inputs. -/
theorem mixture_sound (A : ι → Observable (Fin d)) (E : Observable (Fin d))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (δ : ℝ) (hdom : E.1 ≤ mixture A w + δ • 1) (ρ : 𝒟 (Fin d)) :
    score ρ E ≤ best A ρ + δ * (ρ.trace : ℝ) := by
  have hsumle : ∑ i, w i * score ρ (A i) ≤ best A ρ := by
    calc
      _ ≤ ∑ i, w i * best A ρ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (score_le_best A ρ i) (hw i)
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  calc
    score ρ E ≤ ⟪mixture A w + δ • 1, ρ.1⟫_ℝ :=
      HermitianMat.inner_mono' ρ.2.1 hdom
    _ = (∑ i, w i * score ρ (A i)) + δ * (ρ.trace : ℝ) := by
      simp [mixture, score, HermitianMat.inner_add_left, sum_inner,
        HermitianMat.inner_smul_left, HermitianMat.one_inner]
    _ ≤ _ := add_le_add_right hsumle _

/-- Normalized inputs pay the ordinary additive tolerance. -/
theorem mixture_sound_normalized (A : ι → Observable (Fin d)) (E : Observable (Fin d))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (δ : ℝ) (hdom : E.1 ≤ mixture A w + δ • 1) (ρ : 𝒟 (Fin d))
    (hρ : ρ.trace = 1) : score ρ E ≤ best A ρ + δ := by
  simpa [hρ] using mixture_sound A E w hw hsum δ hdom ρ

/-- Testing all trace-one density matrices detects PSD order, by the Physlib
self-duality theorem and positive trace normalization. -/
theorem nonneg_of_normalized_tests (B : HermitianMat (Fin d) ℂ)
    (h : ∀ ρ : 𝒟 (Fin d), ρ.trace = 1 → 0 ≤ ⟪B, ρ.1⟫_ℝ) : 0 ≤ B := by
  apply (HermitianMat.nonneg_iff_inner_nonneg B).2
  intro C hC
  by_cases hc : C = 0
  · simp [hc]
  have ht : 0 < C.trace := HermitianMat.trace_pos (lt_of_le_of_ne hC (Ne.symm hc))
  have hnorm : ((C.trace⁻¹ : ℝ) • C).trace = 1 := by
    rw [HermitianMat.trace_smul]
    exact inv_mul_cancel₀ ht.ne'
  let ρ : 𝒟 (Fin d) := ⟨C.trace⁻¹ • C,
    smul_nonneg (inv_nonneg.mpr ht.le) hC, hnorm.le⟩
  have hr : ρ.trace = 1 := by
    apply Subtype.ext
    exact hnorm
  have hh := h ρ hr
  change 0 ≤ ⟪B, (C.trace⁻¹ : ℝ) • C⟫_ℝ at hh
  rw [HermitianMat.inner_smul_right] at hh
  by_contra! hneg
  exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg (inv_pos.mpr ht) hneg)

end EffectEnvelope
