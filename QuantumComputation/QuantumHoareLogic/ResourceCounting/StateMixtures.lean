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

public import QuantumComputation.QuantumHoareLogic.ResourceCounting.Loops

/-!
# Expected resource cost of input-state mixtures

For one fixed cost model, expected cost is additive on admissible sums of
subnormalized classical-quantum input states, and homogeneous under state
scaling. No finiteness bound on expected cost is needed.

The proof transports an expectation equation through the existing weakest
precondition duality and guard restriction. Loop costs then use the existing
nonnegative tail-sum formula. This avoids a new state carrier or an assertion
that arbitrary (merely trace-nonincreasing) functions in the Q monad are linear.
-/

@[expose] public section

open Operator QProg
open scoped NNReal ENNReal QHLExpectation InnerProductSpace

namespace ResourceCounting

variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

omit [DecidableEq Var] [NeZero d] in
private theorem expect_restrict_eq (guard : Store Var → Prop) [DecidablePred guard]
    (Δ : CQState (Store Var) d) (θ : CQAssertion (Store Var) d) :
    expect (Δ.restrict guard) θ =
      expect Δ (fun s ↦ if guard s then θ s else ⊥) := by
  rw [show (fun s ↦ if guard s then θ s else ⊥) =
      (fun s ↦ if guard s then θ s else (⊥ : CQAssertion (Store Var) d) s) by rfl,
    expect_ite_partition guard, expect_bot, add_zero]

omit [DecidableEq Var] [NeZero d] in
private theorem weighted_expect_restrict (guard : Store Var → Prop) [DecidablePred guard]
    {a b : ℝ≥0} {Δ Δ₁ Δ₂ : CQState (Store Var) d}
    (h : ∀ θ : CQAssertion (Store Var) d,
      expect Δ θ = (a : ℝ) * expect Δ₁ θ + (b : ℝ) * expect Δ₂ θ) :
    ∀ θ : CQAssertion (Store Var) d, expect (Δ.restrict guard) θ =
      (a : ℝ) * expect (Δ₁.restrict guard) θ + (b : ℝ) * expect (Δ₂.restrict guard) θ := by
  intro θ
  rw [expect_restrict_eq guard, expect_restrict_eq guard, expect_restrict_eq guard]
  exact h _

private theorem weighted_expect_interp (program : QProg Var d)
    {a b : ℝ≥0} {Δ Δ₁ Δ₂ : CQState (Store Var) d}
    (h : ∀ θ : CQAssertion (Store Var) d,
      expect Δ θ = (a : ℝ) * expect Δ₁ θ + (b : ℝ) * expect Δ₂ θ) :
    ∀ θ : CQAssertion (Store Var) d, expect ((interp program).toStateFun Δ) θ =
      (a : ℝ) * expect ((interp program).toStateFun Δ₁) θ +
        (b : ℝ) * expect ((interp program).toStateFun Δ₂) θ := by
  intro θ
  rw [← expect_wp program Δ θ, ← expect_wp program Δ₁ θ, ← expect_wp program Δ₂ θ]
  exact h _

omit [DecidableEq Var] [NeZero d] in
private theorem weighted_trace
    {a b : ℝ≥0} {Δ Δ₁ Δ₂ : CQState (Store Var) d}
    (h : ∀ θ : CQAssertion (Store Var) d,
      expect Δ θ = (a : ℝ) * expect Δ₁ θ + (b : ℝ) * expect Δ₂ θ) :
    (Δ.trace : ℝ≥0∞) = (a : ℝ≥0∞) * Δ₁.trace + (b : ℝ≥0∞) * Δ₂.trace := by
  have ht := h ⊤
  simp only [expect_top] at ht
  have hn : Δ.trace = a * Δ₁.trace + b * Δ₂.trace := by exact_mod_cast ht
  rw [hn, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]

/-- A weighted expectation identity for input states is preserved by the
semantic resource-cost functional, even for loops with infinite expected cost.
The coefficients are finite, nonnegative weights; there is no cost-model change. -/
theorem expectedCost_eq_weighted_add_of_expect_eq (model : CostModel d) (program : QProg Var d)
    (a b : ℝ≥0) (Δ Δ₁ Δ₂ : CQState (Store Var) d)
    (h : ∀ θ : CQAssertion (Store Var) d,
      expect Δ θ = (a : ℝ) * expect Δ₁ θ + (b : ℝ) * expect Δ₂ θ) :
    expectedCost model program Δ =
      (a : ℝ≥0∞) * expectedCost model program Δ₁ + (b : ℝ≥0∞) * expectedCost model program Δ₂ := by
  induction program generalizing Δ Δ₁ Δ₂ with
  | skip => simp
  | abort => simp
  | assign x e =>
      simp only [expectedCost_assign, weighted_trace h]
      ring
  | qMeasure x measurement =>
      simp only [expectedCost_qMeasure, weighted_trace h]
      ring
  | qSet =>
      simp only [expectedCost_qSet, weighted_trace h]
      ring
  | qAssign unitary =>
      simp only [expectedCost_qAssign, weighted_trace h]
      ring
  | qSeq first second ih₁ ih₂ =>
      simp only [expectedCost_qSeq]
      rw [ih₁ Δ Δ₁ Δ₂ h, ih₂ _ _ _ (weighted_expect_interp first h)]
      ring
  | qIf guard yes no ih₁ ih₂ =>
      simp only [expectedCost_qIf]
      rw [ih₁ _ _ _ (weighted_expect_restrict guard h),
        ih₂ _ _ _ (weighted_expect_restrict (¬ guard ·) h)]
      ring
  | qWhile guard body ih =>
      have ha (n : ℕ) : ∀ θ : CQAssertion (Store Var) d,
          expect (activeIter guard body n Δ) θ =
            (a : ℝ) * expect (activeIter guard body n Δ₁) θ +
              (b : ℝ) * expect (activeIter guard body n Δ₂) θ := by
        induction n with
        | zero =>
            simpa only [activeIter_zero] using weighted_expect_restrict guard h
        | succ n hn =>
            simp only [activeIter_succ']
            exact weighted_expect_restrict guard (weighted_expect_interp body hn)
      simp only [expectedCost_qWhile_eq_tsum]
      rw [show (∑' n, expectedCost model body (activeIter guard body n Δ)) =
          ∑' n, ((a : ℝ≥0∞) * expectedCost model body (activeIter guard body n Δ₁) +
            (b : ℝ≥0∞) * expectedCost model body (activeIter guard body n Δ₂)) from
        tsum_congr fun n ↦ ih _ _ _ (ha n),
        ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

/-- Admissible sums of subnormalized inputs have additive expected resource cost. -/
theorem expectedCost_add_state (model : CostModel d) (program : QProg Var d)
    (Δ₁ Δ₂ : CQState (Store Var) d) (h_trace : Δ₁.trace + Δ₂.trace ≤ 1) :
    expectedCost model program (Δ₁.add Δ₂ h_trace) =
      expectedCost model program Δ₁ + expectedCost model program Δ₂ := by
  simpa using expectedCost_eq_weighted_add_of_expect_eq model program 1 1
    (Δ₁.add Δ₂ h_trace) Δ₁ Δ₂ (fun θ ↦ by simpa using expect_state_add Δ₁ Δ₂ h_trace θ)

/-- A valid input state obtained by pointwise rescaling another input state
rescales the cost by the same coefficient. In particular zero scaling is
covered even when the original expected cost is infinite. -/
theorem expectedCost_eq_smul_of_state (model : CostModel d) (program : QProg Var d)
    (a : ℝ≥0) (Δ scaled : CQState (Store Var) d)
    (h : ∀ s, (scaled s).1 = (a : ℝ) • (Δ s).1) :
    expectedCost model program scaled = (a : ℝ≥0∞) * expectedCost model program Δ := by
  have he (θ : CQAssertion (Store Var) d) : expect scaled θ = (a : ℝ) * expect Δ θ := by
    unfold expect
    rw [← tsum_mul_left]
    exact tsum_congr fun s ↦ by simp [h]
  simpa using expectedCost_eq_weighted_add_of_expect_eq model program a 0 scaled Δ 0
    (fun θ ↦ by simpa using he θ)

@[simp] theorem expectedCost_zero_state (model : CostModel d) (program : QProg Var d) :
    expectedCost model program (0 : CQState (Store Var) d) = 0 := by
  simpa using expectedCost_eq_weighted_add_of_expect_eq model program 0 0 0 0 0
    (fun _ ↦ by simp)

/-- Split an input by any classical predicate and add the two separate costs.
The program need not test that predicate itself. -/
theorem expectedCost_restrict_add_not (model : CostModel d) (program : QProg Var d)
    (guard : Store Var → Prop) [DecidablePred guard] (Δ : CQState (Store Var) d) :
    expectedCost model program Δ =
      expectedCost model program (Δ.restrict guard) +
        expectedCost model program (Δ.restrict (¬ guard ·)) := by
  simpa using expectedCost_eq_weighted_add_of_expect_eq model program 1 1 Δ
    (Δ.restrict guard) (Δ.restrict (¬ guard ·))
    (fun θ ↦ by simpa using expect_ite_partition guard Δ θ θ)

end ResourceCounting
