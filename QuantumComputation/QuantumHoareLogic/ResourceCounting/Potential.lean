/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumComputation.QuantumHoareLogic.ResourceCounting.Loops

/-!
# Potential certificates for loop resource bounds

Instead of computing an infinite expected-cost sum, a nonnegative potential on
active classical-quantum states can certify a bound. The certificate pays the
current body cost and leaves the potential of the next active state. This is a
one-sided bound; no claim that every potential is exact is needed.

We also obtain a termination certificate by paying the active trace at every
step, and give a deterministic assignment loop attaining the cost bound.
-/

@[expose] public section

open Operator QProg QMonad.Q
open scoped ENNReal NNReal QHLExpectation

namespace ResourceCounting

variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- A nonnegative potential pays every finite prefix, with the terminal
potential retained. No subtraction is used, even at infinite values. -/
theorem sum_range_add_potential_le (charge potential : ℕ → ℝ≥0∞)
    (step : ∀ n, charge n + potential (n + 1) ≤ potential n) (N : ℕ) :
    (∑ i ∈ Finset.range N, charge i) + potential N ≤ potential 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add le_rfl (step n)).trans ih

private theorem tsum_le_of_potential (charge potential : ℕ → ℝ≥0∞)
    (step : ∀ n, charge n + potential (n + 1) ≤ potential n) :
    ∑' n, charge n ≤ potential 0 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n ↦ ?_
  exact (le_add_of_nonneg_right (show 0 ≤ potential n from zero_le)).trans
    (sum_range_add_potential_le charge potential step n)

/-- A path-specific cost certificate; the premise concerns the actual
substates entering the loop body, including subnormalized states. -/
theorem expectedCost_qWhile_le_potential_on_path (model : CostModel d)
    (guard : Store Var → Prop) [DecidablePred guard] (body : QProg Var d)
    (state : CQState (Store Var) d) (potential : CQState (Store Var) d → ℝ≥0∞)
    (step : ∀ n,
      expectedCost model body (activeIter guard body n state) +
        potential (activeIter guard body (n + 1) state) ≤
          potential (activeIter guard body n state)) :
    expectedCost model (.qWhile guard body) state ≤ potential (state.restrict guard) := by
  rw [expectedCost_qWhile_eq_tsum]
  simpa only [activeIter_zero] using
    (tsum_le_of_potential
      (fun n ↦ expectedCost model body (activeIter guard body n state))
      (fun n ↦ potential (activeIter guard body n state)) step)

/-- The same certificate expressed as a one-step inequality on CQ states. -/
theorem expectedCost_qWhile_le_potential (model : CostModel d)
    (guard : Store Var → Prop) [DecidablePred guard] (body : QProg Var d)
    (potential : CQState (Store Var) d → ℝ≥0∞)
    (step : ∀ s, expectedCost model body s +
      potential (((interp body).toStateFun s).restrict guard) ≤ potential s)
    (state : CQState (Store Var) d) :
    expectedCost model (.qWhile guard body) state ≤ potential (state.restrict guard) := by
  apply expectedCost_qWhile_le_potential_on_path
  intro n
  rw [activeIter_succ']
  exact step _

/-- An assertion-expectation certificate is a special case of the state
potential. The real scale permits cost bounds larger than unit probability. -/
theorem expectedCost_qWhile_le_assertion_potential (model : CostModel d)
    (guard : Store Var → Prop) [DecidablePred guard] (body : QProg Var d)
    (scale : ℝ) (θ : CQAssertion (Store Var) d)
    (step : ∀ s, expectedCost model body s +
      ENNReal.ofReal (scale * 𝔼[((interp body).toStateFun s).restrict guard ⊨ θ]) ≤
        ENNReal.ofReal (scale * 𝔼[s ⊨ θ]))
    (state : CQState (Store Var) d) :
    expectedCost model (.qWhile guard body) state ≤
      ENNReal.ofReal (scale * 𝔼[state.restrict guard ⊨ θ]) :=
  expectedCost_qWhile_le_potential model guard body
    (fun s ↦ ENNReal.ofReal (scale * 𝔼[s ⊨ θ])) step state

/-- A potential paying the mass entering every iteration bounds expected
iterations, without requiring that any particular cost model charge one. -/
theorem expectedIterations_le_potential
    (guard : Store Var → Prop) [DecidablePred guard] (body : QProg Var d)
    (potential : CQState (Store Var) d → ℝ≥0∞)
    (step : ∀ s, (s.trace : ℝ≥0∞) +
      potential (((interp body).toStateFun s).restrict guard) ≤ potential s)
    (state : CQState (Store Var) d) :
    expectedIterations guard body state ≤ potential (state.restrict guard) := by
  have hs : ∀ n, ((activeIter guard body n state).trace : ℝ≥0∞) +
      potential (activeIter guard body (n + 1) state) ≤
        potential (activeIter guard body n state) := by
    intro n
    rw [activeIter_succ']
    exact step _
  simpa only [expectedIterations, activeIter_zero] using
    (tsum_le_of_potential
      (fun n ↦ ((activeIter guard body n state).trace : ℝ≥0∞))
      (fun n ↦ potential (activeIter guard body n state)) hs)

/-- Paying active trace from a finite initial potential implies trace
conservation of the loop, provided each execution of the body is lossless. -/
theorem trace_qWhile_of_finite_potential
    (guard : Store Var → Prop) [DecidablePred guard] {body : QProg Var d}
    (hbody : Lossless body) (potential : CQState (Store Var) d → ℝ≥0∞)
    (step : ∀ s, (s.trace : ℝ≥0∞) +
      potential (((interp body).toStateFun s).restrict guard) ≤ potential s)
    (state : CQState (Store Var) d) (finite : potential (state.restrict guard) ≠ ⊤) :
    ((interp (.qWhile guard body)).toStateFun state).trace = state.trace :=
  trace_qWhile_of_expectedIterations_ne_top hbody
    (ne_top_of_le_ne_top finite
      (expectedIterations_le_potential guard body potential step state))

/-- Persistent positive surviving mass forces every iteration potential
certificate to have infinite initial value. -/
theorem iteration_potential_top_of_active_floor
    (guard : Store Var → Prop) [DecidablePred guard] (body : QProg Var d)
    (potential : CQState (Store Var) d → ℝ≥0∞)
    (step : ∀ s, (s.trace : ℝ≥0∞) +
      potential (((interp body).toStateFun s).restrict guard) ≤ potential s)
    (state : CQState (Store Var) d) (ε : ℝ≥0) (hε : 0 < ε)
    (floor : ∀ n, ε ≤ (activeIter guard body n state).trace) :
    potential (state.restrict guard) = ⊤ := by
  by_contra hfinite
  have hcost := ne_top_of_le_ne_top hfinite
    (expectedIterations_le_potential guard body potential step state)
  have hsum : (∑' n, ((activeIter guard body n state).trace : ℝ≥0∞)) ≠ ⊤ := hcost
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum
  have hz : (ε : ℝ≥0∞) ≤ 0 :=
    ge_of_tendsto' ht (fun n ↦ by exact_mod_cast floor n)
  exact (not_le_of_gt (by exact_mod_cast hε)) hz

namespace PotentialExamples

/-- Charge one unit per classical assignment, zero for other operations. -/
def assignmentOnly (d : ℕ) : CostModel d :=
  { CostModel.zero d with assignmentCost := 1 }

private theorem assign_zero_active_trace (x : Var) (s : CQState (Store Var) d) :
    (((interp (.assign x 0 : QProg Var d)).toStateFun s).restrict
      (fun store ↦ store x ≠ 0)).trace = 0 := by
  have hw : wp (.assign x 0 : QProg Var d) (fun store ↦ ⌜store x ≠ 0⌝) = ⊥ := by
    funext store
    rw [wp_assign, CQAssertion.subst_apply]
    simp
  have he := expect_wp (.assign x 0 : QProg Var d) s
    (fun store ↦ ⌜store x ≠ 0⌝)
  rw [hw, expect_bot, expect_ofProp] at he
  exact_mod_cast he.symm

/-- The state-trace potential pays for a single deterministic assignment
that exits the loop. -/
theorem assign_zero_cost_certificate (x : Var) (state : CQState (Store Var) d) :
    expectedCost (assignmentOnly d) (.qWhile (fun s ↦ s x ≠ 0) (.assign x 0)) state ≤
      (state.restrict (fun s ↦ s x ≠ 0)).trace := by
  refine expectedCost_qWhile_le_potential (assignmentOnly d)
    (fun s : Store Var ↦ s x ≠ 0) (.assign x 0) (fun s ↦ (s.trace : ℝ≥0∞)) ?_ state
  intro s
  rw [expectedCost_assign, assign_zero_active_trace x s]
  simp [assignmentOnly]

/-- Equality for every input state: exactly the guarded input mass pays one
assignment, and no mass enters a second iteration. -/
theorem assign_zero_cost_exact (x : Var) (state : CQState (Store Var) d) :
    expectedCost (assignmentOnly d) (.qWhile (fun s ↦ s x ≠ 0) (.assign x 0)) state =
      (state.restrict (fun s ↦ s x ≠ 0)).trace := by
  have hz : (activeIter (fun s ↦ s x ≠ 0) (.assign x 0) 1 state).trace = 0 := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, activeIter_succ']
    exact assign_zero_active_trace x _
  have hc : ∀ s : CQState (Store Var) d,
      expectedCost (assignmentOnly d) (.assign x 0) s = (s.trace : ℝ≥0∞) * 1 := by
    intro s
    simp [assignmentOnly]
  rw [expectedCost_qWhile_eq_mul hc, mul_one, expectedIterations_eq_sum hz]
  simp

/-- A skip body preserves all mass under an always-true guard. Hence it
cannot have a finite iteration potential at any positive-mass input. -/
theorem skip_true_no_finite_iteration_potential
    (potential : CQState (Store Var) d → ℝ≥0∞)
    (step : ∀ s, (s.trace : ℝ≥0∞) +
      potential (((interp (.skip : QProg Var d)).toStateFun s).restrict
        (fun _ ↦ True)) ≤ potential s)
    (state : CQState (Store Var) d) (htrace : 0 < state.trace) :
    potential state = ⊤ := by
  have ha : ∀ n, activeIter (fun _ : Store Var ↦ True) (.skip : QProg Var d) n state =
      state := by
    intro n
    induction n with
    | zero => rw [activeIter_zero, CQState.restrict_true]
    | succ n ih =>
        rw [activeIter_succ', ih, interp_skip, toStateFun_pure, CQState.restrict_true]
  simpa only [CQState.restrict_true] using
    (iteration_potential_top_of_active_floor
      (fun _ : Store Var ↦ True) (.skip : QProg Var d) potential step state state.trace
      htrace (fun n ↦ by rw [ha n]))

end PotentialExamples
end ResourceCounting
