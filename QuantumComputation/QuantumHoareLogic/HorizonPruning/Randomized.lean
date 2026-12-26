/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning

/-! # A uniform randomized finite-horizon pruning certificate

For a specified terminal assertion, the continuation-wise stage witnesses
choose one product law of retained paths independently of the input CQ state.
The law controls every input ensemble, and the error is the expected
surviving-prefix trace ledger. The same statement holds in Loewner order
store by store, with actual prefix survival effects instead of scalar caps.
This is not a common deterministic path or a law for every terminal effect.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning QProg QMonad QMonad.Q
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.Randomized

variable {Var : Type} {d : ℕ} {ι : Type*} [DecidableEq Var] [NeZero d]
variable [Fintype ι] [Nonempty ι]

/-- A product law of stage choices. Each simplex is fixed independently of
the input ensemble and of all previous sampled choices. -/
inductive Law : List (Stage Var d ι) → Type _
  | nil : Law []
  | cons {s : Stage Var d ι} {ss : List (Stage Var d ι)} :
      (w : ι → ℝ) → (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → Law ss → Law (s :: ss)

namespace Law

/-- Expectation under the finite product law, for values in a real module.
No enumeration of a dependent path type is required. -/
noncomputable def average {M : Type*} [AddCommMonoid M] [Module ℝ M] :
    {ss : List (Stage Var d ι)} → (law : Law ss) → (ChoicePath ss → M) → M
  | _, .nil, f => f .nil
  | _, .cons w _ _ tail, f =>
      ∑ i, w i • average tail (fun path ↦ f (.cons i path))

omit [Nonempty ι] in
theorem average_const {ss : List (Stage Var d ι)} (law : Law ss) (c : ℝ) :
    law.average (fun _ ↦ c) = c := by
  induction law with
  | nil => rfl
  | cons w hw hsum tail ih =>
    simp only [average, ih, smul_eq_mul]
    rw [← Finset.sum_mul, hsum, one_mul]

omit [Nonempty ι] in
theorem average_mono {ss : List (Stage Var d ι)} (law : Law ss)
    (f g : ChoicePath ss → ℝ) (h : ∀ path, f path ≤ g path) :
    law.average f ≤ law.average g := by
  induction law with
  | nil => exact h .nil
  | cons w hw hsum tail ih =>
    simp only [average, smul_eq_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (ih (fun p ↦ f (.cons i p)) (fun p ↦ g (.cons i p)) (fun p ↦ h (.cons i p))) (hw i)

omit [Nonempty ι] in
theorem average_add {ss : List (Stage Var d ι)} (law : Law ss)
    (f g : ChoicePath ss → ℝ) :
    law.average (fun path ↦ f path + g path) = law.average f + law.average g := by
  induction law with
  | nil => rfl
  | cons w hw hsum tail ih =>
    simp only [average, ih, smul_eq_mul, mul_add, Finset.sum_add_distrib]

omit [Nonempty ι] in
theorem average_inner {ss : List (Stage Var d ι)} (law : Law ss)
    (f : ChoicePath ss → HermitianMat (Fin d) ℂ) (R : HermitianMat (Fin d) ℂ) :
    ⟪law.average f, R⟫_ℝ = law.average (fun path ↦ ⟪f path, R⟫_ℝ) := by
  induction law with
  | nil => rfl
  | cons w hw hsum tail ih =>
    simp only [average, sum_inner, HermitianMat.inner_smul_left, ih, smul_eq_mul]

end Law

/-- The actual state after executing a finite program prefix. -/
noncomputable def runPrefix : List (QProg Var d) → CQState (Store Var) d →
    CQState (Store Var) d
  | [], Δ => Δ
  | p :: ps, Δ => runPrefix ps ((interp p).toStateFun Δ)

theorem runPrefix_append (ps qs : List (QProg Var d)) (Δ : CQState (Store Var) d) :
    runPrefix (ps ++ qs) Δ = runPrefix qs (runPrefix ps Δ) := by
  induction ps generalizing Δ with
  | nil => rfl
  | cons p ps ih => exact ih ((interp p).toStateFun Δ)

theorem expect_sequenceWP (ps : List (QProg Var d)) (Δ : CQState (Store Var) d)
    (Θ : CQAssertion (Store Var) d) :
    expect Δ (sequenceWP ps Θ) = expect (runPrefix ps Δ) Θ := by
  induction ps generalizing Δ with
  | nil => rfl
  | cons p ps ih =>
    change expect Δ (wp p (sequenceWP ps Θ)) = _
    rw [expect_wp]
    exact ih ((interp p).toStateFun Δ)

/-- The actual prefix-survival effect ledger. Each term is the weakest
precondition of top through the corresponding already-retained prefix.
These nonnegative matrices need not themselves be bounded above by one. -/
noncomputable def ledgerEffect :
    {ss : List (Stage Var d ι)} → ChoicePath ss → List (QProg Var d) →
      Store Var → HermitianMat (Fin d) ℂ
  | _, .nil, _, _ => 0
  | _, .cons (s := s) i tail, ps, σ =>
      s.tolerance • (sequenceWP ps (⊤ : CQAssertion (Store Var) d) σ).1 +
        ledgerEffect tail (ps ++ [s.retained i]) σ

omit [Nonempty ι] in
theorem ledgerEffect_inner {ss : List (Stage Var d ι)} (path : ChoicePath ss)
    (ps : List (QProg Var d)) (σ : Store Var) (ρ : 𝒟 (Fin d)) :
    ⟪ledgerEffect path ps σ, ρ.1⟫_ℝ =
      path.traceLedger (runPrefix ps (pointState σ ρ)) := by
  induction path generalizing ps with
  | nil => simp [ledgerEffect, ChoicePath.traceLedger]
  | @cons s ss i tail ih =>
    have ht : ⟪(sequenceWP ps (⊤ : CQAssertion (Store Var) d) σ).1, ρ.1⟫_ℝ =
        ((runPrefix ps (pointState σ ρ)).trace : ℝ) := by
      have he := expect_sequenceWP ps (pointState σ ρ)
        (⊤ : CQAssertion (Store Var) d)
      rw [expect_pointState, expect_top] at he
      exact he
    simp only [ledgerEffect, ChoicePath.traceLedger, HermitianMat.inner_add_left,
      HermitianMat.inner_smul_left, ht, ih, runPrefix_append, runPrefix]

/-- One fixed product law works for **every input** to the specified
terminal assertion, with its exact expected surviving-input ledger. -/
theorem finite_horizon_law (ss : List (Stage Var d ι))
    (Θ : CQAssertion (Store Var) d) :
    ∃ law : Law ss, ∀ Δ : CQState (Store Var) d,
      expect Δ (sequenceWP (ss.map Stage.original) Θ) ≤
        law.average (fun p ↦ expect Δ (sequenceWP p.programs Θ)) +
        law.average (fun p ↦ p.traceLedger Δ) := by
  induction ss with
  | nil => exact ⟨.nil, fun Δ ↦ by simp [Law.average, sequenceWP,
      ChoicePath.programs, ChoicePath.traceLedger]⟩
  | cons s ss ih =>
    let suffix := sequenceWP (ss.map Stage.original) Θ
    obtain ⟨w, hw, hsum, hdom⟩ := s.uniform suffix
    obtain ⟨tail, ht⟩ := ih
    refine ⟨.cons w hw hsum tail, fun Δ ↦ ?_⟩
    let Δ' (i : ι) := (interp (s.retained i)).toStateFun Δ
    let A (i : ι) := tail.average (fun p ↦ expect (Δ' i) (sequenceWP p.programs Θ))
    let B (i : ι) := tail.average (fun p ↦ p.traceLedger (Δ' i))
    have h := weighted_loss (fun i ↦ wp (s.retained i) suffix) (wp s.original suffix)
      w hw hsum s.tolerance hdom Δ
    simp only [expect_wp] at h
    have hh : ∑ i, w i * expect (Δ' i) suffix ≤ ∑ i, w i * (A i + B i) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ht (Δ' i)) (hw i)
    have hconst (i : ι) :
        tail.average (fun p ↦ s.tolerance * (Δ.trace : ℝ) + p.traceLedger (Δ' i)) =
          s.tolerance * (Δ.trace : ℝ) + B i := by
      rw [Law.average_add, Law.average_const]
    change expect Δ (wp s.original suffix) ≤
      (∑ i, w i * tail.average (fun p ↦ expect Δ (wp (s.retained i)
        (sequenceWP p.programs Θ)))) +
      (∑ i, w i * tail.average (fun p ↦ s.tolerance * (Δ.trace : ℝ) +
        p.traceLedger (Δ' i)))
    simp only [expect_wp, hconst]
    change expect ((interp s.original).toStateFun Δ) suffix ≤ (∑ i, w i * A i) +
      (∑ i, w i * (s.tolerance * (Δ.trace : ℝ) + B i))
    change expect ((interp s.original).toStateFun Δ) suffix ≤
      (∑ i, w i * expect (Δ' i) suffix) + s.tolerance * (Δ.trace : ℝ) at h
    simp only [mul_add, Finset.sum_add_distrib] at hh ⊢
    rw [← Finset.sum_mul, hsum, one_mul]
    linarith only [h, hh]

/-- The uniform randomized pruning certificate as actual storewise Loewner
domination. The same law supplies both the final mixed effects and the
weighted prefix-survival effects. -/
theorem finite_horizon_operator (ss : List (Stage Var d ι))
    (Θ : CQAssertion (Store Var) d) :
    ∃ law : Law ss, ∀ σ,
      (sequenceWP (ss.map Stage.original) Θ σ).1 ≤
        law.average (fun p ↦ (sequenceWP p.programs Θ σ).1) +
        law.average (fun p ↦ ledgerEffect p [] σ) := by
  obtain ⟨law, h⟩ := finite_horizon_law ss Θ
  refine ⟨law, fun σ ↦ ?_⟩
  apply sub_nonneg.mp
  apply nonneg_of_normalized_tests
  intro ρ _hρ
  have hh := h (pointState σ ρ)
  simp only [expect_pointState, score] at hh
  rw [HermitianMat.inner_sub_right, HermitianMat.inner_add_left,
    Law.average_inner, Law.average_inner]
  simp only [ledgerEffect_inner, runPrefix]
  linarith only [hh]

end HorizonPruning.Randomized
