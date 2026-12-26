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

public import QuantumComputation.QuantumHoareLogic.WP
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Information envelope of a finite menu of quantum programs

For finitely many subnormalized cq-states with total trace at most one, compare
choosing a single program for the sum with choosing a program separately for each
recorded branch. The premium is the smallest sum of branchwise action gaps. The
decomposition is supplied by the caller: no arbitrary decomposition is assumed
to be physically observable. A classical recorded Boolean guard can implement
its two-branch instance using the existing `QProg.qIf`.
-/

@[expose] public section

open QProg QMonad
open scoped BigOperators NNReal QHLExpectation

namespace InformationEnvelope

variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]
variable {I A : Type*} [Fintype I] [Fintype A] [Nonempty A]

/-- The score of action `a` on the actual (possibly subnormalized) branch `i`. -/
noncomputable def branchScore (Δ : I → CQState (Store Var) d) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (i : I) (a : A) : ℝ :=
  expect (Δ i) (wp (p a) θ)

/-- Score when the branch is hidden and one action is used on its actual sum. -/
noncomputable def coarseScore (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (a : A) : ℝ :=
  expect (CQState.sum Δ h) (wp (p a) θ)

omit [Fintype A] [Nonempty A] in
theorem coarseScore_eq_sum (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (a : A) :
    coarseScore Δ h p θ a = ∑ i, branchScore Δ p θ i a :=
  expect_state_sum Δ h (wp (p a) θ)

/-- The best score on one branch. The menu is nonempty, so the maximum exists. -/
noncomputable def rowBest (Δ : I → CQState (Store Var) d) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (i : I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (branchScore Δ p θ i)

/-- The envelope when the branch is recorded and the action may depend on it. -/
noncomputable def fineValue (Δ : I → CQState (Store Var) d) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) : ℝ :=
  ∑ i, rowBest Δ p θ i

/-- The envelope when only the sum of the branches is available. -/
noncomputable def coarseValue (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (coarseScore Δ h p θ)

/-- A branch-dependent policy applied to recorded branches. -/
noncomputable def policyScore (Δ : I → CQState (Store Var) d) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (π : I → A) : ℝ :=
  ∑ i, branchScore Δ p θ i (π i)

/-- The actual sum of the output cq-states under a branch-dependent policy.
Trace nonincrease of program interpretation supplies the subnormalization proof. -/
noncomputable def policyOutput (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d) (π : I → A) :
    CQState (Store Var) d :=
  CQState.sum (fun i ↦ (interp (p (π i))).toStateFun (Δ i))
    ((Finset.sum_le_sum fun i _ ↦
      (interp (p (π i))).trace_toStateFun_le (Δ i)).trans h)

omit [Fintype A] [Nonempty A] in
theorem policyScore_eq_expect_output (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (π : I → A) :
    policyScore Δ p θ π = expect (policyOutput Δ h p π) θ := by
  unfold policyScore policyOutput
  rw [expect_state_sum]
  exact Finset.sum_congr rfl fun i _ ↦ expect_wp (p (π i)) (Δ i) θ

omit [Fintype I] in
theorem branchScore_le_rowBest (Δ : I → CQState (Store Var) d) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (i : I) (a : A) :
    branchScore Δ p θ i a ≤ rowBest Δ p θ i :=
  Finset.le_sup' _ (Finset.mem_univ a)

omit [Fintype I] in
theorem exists_rowBest (Δ : I → CQState (Store Var) d) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (i : I) :
    ∃ a, rowBest Δ p θ i = branchScore Δ p θ i a := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (branchScore Δ p θ i)
  exact ⟨a, ha⟩

theorem policyScore_le_fineValue (Δ : I → CQState (Store Var) d) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (π : I → A) :
    policyScore Δ p θ π ≤ fineValue Δ p θ :=
  Finset.sum_le_sum fun i _ ↦ branchScore_le_rowBest Δ p θ i (π i)

theorem fineValue_attained (Δ : I → CQState (Store Var) d) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) :
    ∃ π : I → A, fineValue Δ p θ = policyScore Δ p θ π := by
  classical
  choose π hπ using exists_rowBest Δ p θ
  exact ⟨π, Finset.sum_congr rfl fun i _ ↦ hπ i⟩

/-- The observed envelope is achieved as the expectation of a genuine output cq-state. -/
theorem fineValue_output_attained (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) :
    ∃ π : I → A, fineValue Δ p θ = expect (policyOutput Δ h p π) θ := by
  obtain ⟨π, hπ⟩ := fineValue_attained Δ p θ
  exact ⟨π, hπ.trans (policyScore_eq_expect_output Δ h p θ π)⟩

theorem coarseScore_le_coarseValue (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (a : A) :
    coarseScore Δ h p θ a ≤ coarseValue Δ h p θ :=
  Finset.le_sup' _ (Finset.mem_univ a)

theorem coarseValue_attained (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) :
    ∃ a, coarseValue Δ h p θ = coarseScore Δ h p θ a := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (coarseScore Δ h p θ)
  exact ⟨a, ha⟩

/-- Access to the recorded branch cannot lower the optimal score. -/
theorem coarseValue_le_fineValue (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) :
    coarseValue Δ h p θ ≤ fineValue Δ p θ := by
  unfold coarseValue
  apply Finset.sup'_le
  intro a _
  rw [coarseScore_eq_sum]
  exact policyScore_le_fineValue Δ p θ fun _ ↦ a

/-- The total gap charged by committing to a single action on all branches. -/
noncomputable def actionGap (Δ : I → CQState (Store Var) d) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (a : A) : ℝ :=
  ∑ i, (rowBest Δ p θ i - branchScore Δ p θ i a)

theorem actionGap_eq_sub (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) (a : A) :
    actionGap Δ p θ a = fineValue Δ p θ - coarseScore Δ h p θ a := by
  rw [coarseScore_eq_sum, actionGap, Finset.sum_sub_distrib, fineValue]

/-- The value of the branch label is exactly the least total action-gap charge. -/
theorem informationPremium_eq_min_gap (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) :
    fineValue Δ p θ - coarseValue Δ h p θ =
      Finset.univ.inf' Finset.univ_nonempty (actionGap Δ p θ) := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro a _
    rw [actionGap_eq_sub Δ h]
    exact sub_le_sub_left (coarseScore_le_coarseValue Δ h p θ a) _
  · obtain ⟨a, ha⟩ := coarseValue_attained Δ h p θ
    calc
      _ ≤ actionGap Δ p θ a := Finset.inf'_le _ (Finset.mem_univ a)
      _ = _ := by rw [actionGap_eq_sub Δ h, ← ha]

/-- Zero premium holds exactly when an action maximizes every branch score. -/
theorem fineValue_eq_coarseValue_iff (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) :
    fineValue Δ p θ = coarseValue Δ h p θ ↔
      ∃ a : A, ∀ i b, branchScore Δ p θ i b ≤ branchScore Δ p θ i a := by
  constructor
  · intro he
    obtain ⟨a, ha⟩ := coarseValue_attained Δ h p θ
    have hz : actionGap Δ p θ a = 0 := by rw [actionGap_eq_sub Δ h, he, ha, sub_self]
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤
        rowBest Δ p θ i - branchScore Δ p θ i a :=
      fun i _ ↦ sub_nonneg.mpr (branchScore_le_rowBest Δ p θ i a)
    have hh := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hz
    refine ⟨a, fun i b ↦ ?_⟩
    exact (branchScore_le_rowBest Δ p θ i b).trans (sub_eq_zero.mp (hh i (Finset.mem_univ i))).le
  · rintro ⟨a, ha⟩
    have hh (i : I) : rowBest Δ p θ i = branchScore Δ p θ i a := by
      apply le_antisymm
      · unfold rowBest
        exact Finset.sup'_le _ _ fun b _ ↦ ha i b
      · exact branchScore_le_rowBest Δ p θ i a
    have hc : fineValue Δ p θ = coarseScore Δ h p θ a := by
      rw [coarseScore_eq_sum, fineValue]
      exact Finset.sum_congr rfl fun i _ ↦ hh i
    exact le_antisymm (hc.le.trans (coarseScore_le_coarseValue Δ h p θ a))
      (coarseValue_le_fineValue Δ h p θ)

omit [Fintype I] [Fintype A] [Nonempty A] in
/-- No branch score exceeds the probability mass of its subnormalized state. -/
theorem branchScore_le_trace (Δ : I → CQState (Store Var) d)
    (p : A → QProg Var d) (θ : CQAssertion (Store Var) d) (i : I) (a : A) :
    branchScore Δ p θ i a ≤ (Δ i).trace := by
  unfold branchScore
  rw [← expect_top (Δ i)]
  exact expect_mono le_rfl le_top

omit [Fintype I] [Fintype A] [Nonempty A] in
/-- Zero-mass branches do not contribute a score; no conditional probability is used. -/
theorem branchScore_eq_zero_of_trace_zero (Δ : I → CQState (Store Var) d)
    (p : A → QProg Var d) (θ : CQAssertion (Store Var) d) (i : I)
    (hi : (Δ i).trace = 0) (a : A) :
    branchScore Δ p θ i a = 0 := by
  apply le_antisymm
  · simpa [hi] using branchScore_le_trace Δ p θ i a
  · unfold branchScore
    rw [expect_eq_tsum]
    exact tsum_nonneg (expect_term_nonneg _ _)

/-- The fine envelope is still a subprobability expectation. -/
theorem fineValue_le_one (Δ : I → CQState (Store Var) d)
    (h : ∑ i, (Δ i).trace ≤ 1) (p : A → QProg Var d)
    (θ : CQAssertion (Store Var) d) : fineValue Δ p θ ≤ 1 := by
  calc
    _ ≤ ∑ i, ((Δ i).trace : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sup'_le _ _ fun a _ ↦
        branchScore_le_trace Δ p θ i a
    _ ≤ 1 := by exact_mod_cast h

/-- For a genuine recorded classical guard, the two selected programs can be
executed as the existing conditional syntax, and their scores add exactly. -/
theorem expect_observed_guard (Δ : CQState (Store Var) d)
    (b : Store Var → Prop) [DecidablePred b] (c₁ c₀ : QProg Var d)
    (θ : CQAssertion (Store Var) d) :
    expect Δ (wp (.qIf b c₁ c₀) θ) =
      expect (Δ.restrict b) (wp c₁ θ) + expect (Δ.restrict (¬ b ·)) (wp c₀ θ) := by
  rw [wp_qIf, expect_ite_partition]

end InformationEnvelope
