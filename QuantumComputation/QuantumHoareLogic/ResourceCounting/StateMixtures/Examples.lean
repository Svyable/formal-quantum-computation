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

public import QuantumComputation.QuantumHoareLogic.ResourceCounting.StateMixtures

/-! Two subnormalized input branches, with an exiting loop and a divergent loop. -/

@[expose] public section

open Operator QProg QMonad.Q
open scoped NNReal ENNReal

namespace ResourceCounting.StateMixtureExamples

/-- A single classical store with a subnormalized quantum state in dimension one. -/
noncomputable def pointInput (x : ℤ) (r : unitInterval) : CQState (Store Unit) 1 := by
  classical
  refine ⟨fun σ ↦ if σ = (fun _ : Unit ↦ x) then PartialDensityOperator.single 0 r else 0,
    unitInterval.toNNReal r, ?_, ?_⟩
  · simpa only [apply_ite, PartialDensityOperator.trace_single, PartialDensityOperator.trace_zero]
      using (hasSum_ite_eq (fun _ : Unit ↦ x) (unitInterval.toNNReal r))
  · exact_mod_cast r.2.2

@[simp] theorem trace_pointInput (x : ℤ) (r : unitInterval) :
    (pointInput x r).trace = unitInterval.toNNReal r := by
  classical
  apply CQState.trace_eq_of_hasSum_trace
  change HasSum (fun σ : Store Unit ↦
    (if σ = (fun _ : Unit ↦ x) then PartialDensityOperator.single (0 : Fin 1) r else 0).trace) _
  simpa only [apply_ite, PartialDensityOperator.trace_single, PartialDensityOperator.trace_zero]
    using (hasSum_ite_eq (fun _ : Unit ↦ x) (unitInterval.toNNReal r))

theorem restrict_pointInput (x : ℤ) (r : unitInterval) (guard : Store Unit → Prop)
    [DecidablePred guard] :
    (pointInput x r).restrict guard =
      if guard (fun _ ↦ x) then pointInput x r else 0 := by
  classical
  split_ifs with h
  · apply Subtype.ext
    funext σ
    by_cases hσ : σ = (fun _ : Unit ↦ x)
    · subst σ
      simp [CQState.restrict, pointInput, h]
    · simp [CQState.restrict, pointInput, hσ]
  · apply Subtype.ext
    funext σ
    by_cases hσ : σ = (fun _ : Unit ↦ x)
    · subst σ
      simp [CQState.restrict, pointInput, h]
    · simp [CQState.restrict, pointInput, hσ]

/-- Charge one for assignment and unitary application. -/
def model : CostModel 1 where
  assignmentCost := 1
  measurementCost := fun _ ↦ 0
  resetCost := 0
  unitaryCost := fun _ ↦ 1

/-- Continue only on the store with value one. -/
def guard (s : Store Unit) : Prop := s () = 1

instance : DecidablePred guard := fun s ↦ inferInstanceAs (Decidable (s () = (1 : ℤ)))

/-- Every active branch exits after one assignment. -/
def exitLoop : QProg Unit 1 :=
  .qWhile guard (.assign () (fun _ ↦ 0))

theorem exitLoop_cost (Δ : CQState (Store Unit) 1) :
    expectedCost model exitLoop Δ = (Δ.restrict guard).trace := by
  have hactive : activeIter guard (.assign () (fun _ ↦ 0)) 1 Δ = 0 := by
    rw [activeIter_succ', activeIter_zero, interp_assign, toStateFun_assign,
      CQState.restrict_assign]
    have hz : ((Δ.restrict guard).restrict fun σ ↦ guard (σ.subst () (fun _ ↦ 0))) = 0 := by
      have he : ((Δ.restrict guard).restrict fun σ ↦ guard (σ.subst () (fun _ ↦ 0))) =
          (Δ.restrict guard).restrict (fun _ ↦ False) := by
        apply CQState.restrict_congr rfl
        intro σ _
        simp [guard]
      rw [he, CQState.restrict_false]
    rw [hz]
    simp [CQState.assign]
  have ht : (activeIter guard (.assign () (fun _ ↦ 0)) 1 Δ).trace = 0 := by
    rw [hactive, CQState.trace_zero]
  unfold exitLoop
  rw [expectedCost_qWhile_eq_mul (cost := 1) (fun state ↦ by simp [model]) Δ,
    mul_one, expectedIterations_eq_sum ht]
  simp

/-- Subnormalized branch masses 1/4 and 1/2; neither is normalized separately. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num⟩
/-- The active branch's half unit of input mass. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num⟩

theorem inputTrace_le : (pointInput 0 quarter).trace + (pointInput 1 half).trace ≤ 1 := by
  rw [trace_pointInput, trace_pointInput]
  change (1 / 4 : ℝ) + 1 / 2 ≤ 1
  norm_num

/-- Only the active half-mass branch executes the assignment. -/
theorem mixed_exitLoop_cost :
    expectedCost model exitLoop ((pointInput 0 quarter).add (pointInput 1 half) inputTrace_le) =
      (1 / 2 : ℝ≥0∞) := by
  rw [expectedCost_add_state, exitLoop_cost, exitLoop_cost,
    restrict_pointInput, restrict_pointInput]
  norm_num [guard]
  have h : unitInterval.toNNReal half = (2 : ℝ≥0)⁻¹ := by
    ext
    rw [NNReal.coe_inv]
    change (1 / 2 : ℝ) = (2 : ℝ)⁻¹
    norm_num
  rw [h, ENNReal.coe_inv (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
  norm_num

/-- Identity-unitary loop: semantically it preserves the state at every
iteration, but the cost model charges one per execution. -/
noncomputable def infiniteLoop : QProg Unit 1 :=
  .qWhile (fun _ ↦ True) (.qAssign (1 : Unitary 1))

theorem infiniteLoop_cost_of_trace_pos (Δ : CQState (Store Unit) 1) (hΔ : 0 < Δ.trace) :
    expectedCost model infiniteLoop Δ = ⊤ := by
  have hiter (n : ℕ) : activeIter (fun _ ↦ True) (.qAssign (1 : Unitary 1)) n Δ = Δ := by
    induction n with
    | zero => simp
    | succ n ih => simp [activeIter_succ', ih]
  unfold infiniteLoop
  rw [expectedCost_qWhile_eq_tsum]
  simp_rw [hiter, expectedCost_qAssign]
  simp only [model, Nat.cast_one, mul_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by exact_mod_cast (ne_of_gt hΔ))

/-- Additivity remains exact with infinite expected cost. -/
theorem mixed_infiniteLoop_cost :
    expectedCost model infiniteLoop
      ((pointInput 0 quarter).add (pointInput 1 half) inputTrace_le) = ⊤ := by
  rw [expectedCost_add_state, infiniteLoop_cost_of_trace_pos (pointInput 1 half)
    (by
      rw [trace_pointInput]
      change (0 : ℝ) < 1 / 2
      norm_num)]
  simp

/-- No probability mass means zero cost even for the divergent loop. -/
theorem zero_infiniteLoop_cost : expectedCost model infiniteLoop 0 = 0 := by simp

end ResourceCounting.StateMixtureExamples
