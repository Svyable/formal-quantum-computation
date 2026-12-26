/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy at https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import QuantumComputation.QuantumHoareLogic.EffectEnvelope

@[expose] public section

open Operator
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace

namespace EffectEnvelope

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Probability weights as an ambient compact convex set. The ambient type
is needed by Sion rather than the subtype convex-space API. -/
private def weights (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

omit [Nonempty ι] in
private theorem weights_convex : Convex ℝ (weights ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  change ∑ i, (a * x i + b * y i) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, mul_one, hab]

omit [Nonempty ι] in
private theorem weights_single (i : ι) [DecidableEq ι] :
    Pi.single i 1 ∈ weights ι := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [Pi.single_apply]
    split <;> norm_num
  · simp

omit [Nonempty ι] in
private theorem weights_compact : IsCompact (weights ι) := by
  have hc : IsClosed (weights ι) := by
    have heq : weights ι = (⋂ i : ι, {w : ι → ℝ | 0 ≤ w i}) ∩
        {w | ∑ i, w i = 1} := by ext w; simp [weights]
    rw [heq]
    apply IsClosed.inter
    · exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  have hk : IsCompact (Set.Icc (0 : ι → ℝ) 1) := isCompact_Icc
  apply IsCompact.of_isClosed_subset hk hc
  intro w hw
  exact ⟨hw.1, fun i ↦ by
    change w i ≤ (1 : ℝ)
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)⟩

/-- Actual trace-one state set, used only as the convex saddle-point domain. -/
private def densitySet (d : ℕ) : Set (HermitianMat (Fin d) ℂ) :=
  {ρ | 0 ≤ ρ ∧ ρ.trace = 1}

private theorem densitySet_convex (d : ℕ) : Convex ℝ (densitySet d) := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ a • x + b • y ∧ (a • x + b • y).trace = 1
  exact ⟨HermitianMat.convex_cone hx.1 hy.1 ha hb, by
    rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul,
      hx.2, hy.2, mul_one, mul_one]
    exact hab⟩

private theorem densitySet_compact (d : ℕ) : IsCompact (densitySet d) := by
  have hc : IsClosed (densitySet d) := by
    apply HermitianMat.isClosed_nonneg.inter
    exact isClosed_singleton.preimage HermitianMat.continuous_trace
  apply IsCompact.of_isClosed_subset HermitianMat.unitInterval_IsCompact hc
  intro ρ hρ
  exact ⟨hρ.1, by simpa [hρ.2] using HermitianMat.le_trace_smul_one hρ.1⟩

private theorem densitySet_nonempty (hd : 0 < d) : (densitySet d).Nonempty := by
  refine ⟨HermitianMat.single ⟨0, hd⟩ 1, HermitianMat.single_nonneg _ zero_le_one, ?_⟩
  exact HermitianMat.trace_single _ _

/-- The converse: every normalized-state loss test holds iff one mixture
of retained effects certifies all of them. Sion minimax chooses the common
mixture; the existing PSD self-duality theorem converts the tests to order.
-/
theorem mixture_complete (hd : 0 < d) (A : ι → Observable (Fin d))
    (E : Observable (Fin d)) (δ : ℝ)
    (h : ∀ ρ : 𝒟 (Fin d), ρ.trace = 1 → score ρ E ≤ best A ρ + δ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ E.1 ≤ mixture A w + δ • 1 := by
  classical
  let X := weights ι
  let Y := densitySet d
  let f : (ι → ℝ) → HermitianMat (Fin d) ℂ → ℝ :=
    fun w ρ ↦ ∑ i, w i * ⟪E.1 - (A i).1, ρ⟫_ℝ
  have cx : Convex ℝ X := weights_convex
  have cy : Convex ℝ Y := densitySet_convex d
  have xn : X.Nonempty := ⟨Pi.single (Classical.choice ‹Nonempty ι›) 1,
    weights_single _⟩
  have hfy (y : HermitianMat (Fin d) ℂ) : Continuous (fun w ↦ f w y) := by
    unfold f
    fun_prop
  have hfx (w : ι → ℝ) : Continuous (f w) := by
    unfold f
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (HermitianMat.inner_bilinForm_Continuous (E.1 - (A i).1))
  have cv (y : HermitianMat (Fin d) ℂ) : ConvexOn ℝ X (fun w ↦ f w y) := by
    refine ⟨cx, ?_⟩
    intro x _ z _ a b _ _ _
    apply le_of_eq
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have cc (w : ι → ℝ) : ConcaveOn ℝ Y (f w) := by
    refine ⟨cy, ?_⟩
    intro x _ y _ a b _ _ _
    apply le_of_eq
    simp only [f, HermitianMat.inner_add_right, HermitianMat.inner_smul_right, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  obtain ⟨w, hw, b, hb, hs⟩ := Sion.exists_isSaddlePointOn
    xn cx (weights_compact)
    (fun y _ ↦ (hfy y).continuousOn.lowerSemicontinuousOn)
    (fun y _ ↦ (cv y).quasiconvexOn)
    cy (densitySet_nonempty hd) (densitySet_compact d)
    (fun w _ ↦ (hfx w).continuousOn.upperSemicontinuousOn)
    (fun w _ ↦ (cc w).quasiconcaveOn)
  have hw' : (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) := hw
  let σ : 𝒟 (Fin d) := ⟨b, hb.1, hb.2.le⟩
  have hsigma : σ.trace = 1 := by
    apply Subtype.ext
    exact hb.2
  obtain ⟨i, _, hi'⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun i ↦ score σ (A i))
  have hiBest : best A σ = score σ (A i) := hi'
  have hf : f (Pi.single i 1) b ≤ δ := by
    have hh := h σ hsigma
    rw [hiBest] at hh
    have heq : f (Pi.single i 1) b = score σ E - score σ (A i) := by
      simp [f, score, Pi.single_apply, HermitianMat.inner_sub_right, σ, Finset.sum_ite_eq']
    rw [heq]
    linarith
  refine ⟨w, hw'.1, hw'.2, sub_nonneg.mp ?_⟩
  apply nonneg_of_normalized_tests
  intro ρ hρ
  have ht : ρ.1.trace = 1 := by
    have he := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hρ
    simpa using he
  have hρY : ρ.1 ∈ Y := ⟨ρ.2.1, ht⟩
  have hh : f w ρ.1 ≤ δ :=
    (hs (Pi.single i 1) (weights_single _) ρ.1 hρY).trans hf
  have heq : f w ρ.1 = ⟪E.1, ρ.1⟫_ℝ - ⟪mixture A w, ρ.1⟫_ℝ := by
    simp only [f, mixture, HermitianMat.inner_sub_right, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw'.2, one_mul, sum_inner, HermitianMat.inner_smul_left]
  rw [heq] at hh
  rw [HermitianMat.inner_sub_right, HermitianMat.inner_add_left,
    HermitianMat.inner_smul_left, HermitianMat.one_inner, ht, mul_one]
  linarith

/-- Exact normalized-state pruning criterion. -/
theorem mixture_iff (hd : 0 < d) (A : ι → Observable (Fin d))
    (E : Observable (Fin d)) (δ : ℝ) :
    (∀ ρ : 𝒟 (Fin d), ρ.trace = 1 → score ρ E ≤ best A ρ + δ) ↔
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ E.1 ≤ mixture A w + δ • 1 := by
  constructor
  · exact mixture_complete hd A E δ
  · rintro ⟨w, hw, hsum, hdom⟩ ρ hρ
    exact mixture_sound_normalized A E w hw hsum δ hdom ρ hρ

end EffectEnvelope
