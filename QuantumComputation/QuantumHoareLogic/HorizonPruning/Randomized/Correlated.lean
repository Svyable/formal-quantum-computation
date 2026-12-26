/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized
public import QuantumComputation.QuantumHoareLogic.EffectEnvelope.Converse

/-! # Optimal correlated finite path certificates on specified CQ inputs

Fix a terminal assertion, a finite menu of actual retained paths and a
finite family of possible input CQ states. The exact minimax certificate
optimizes a single correlated path law against all these inputs. Its dual
is a probability law on the specified input tests; all scores are native
program weakest-precondition expectations. The path law is chosen before
the input is revealed and is not a store-dependent selector. No claim is
made about an unlisted input or all terminal assertions.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.Correlated

variable {Var : Type} {d : ℕ} {ι κ ν : Type*} [DecidableEq Var] [NeZero d]
variable [Fintype ι] [Fintype κ] [Fintype ν]
variable {ss : List (Stage Var d ι)}
variable (paths : κ → ChoicePath ss) (inputs : ν → CQState (Store Var) d)
variable (Θ : CQAssertion (Store Var) d)

/-- Actual loss when the original finite sequence is replaced by the
given retained path at the specified input. -/
noncomputable def pathLoss (i : κ) (j : ν) : ℝ :=
  expect (inputs j) (sequenceWP (ss.map Stage.original) Θ) -
    expect (inputs j) (sequenceWP (paths i).programs Θ)

/-- Loss averaged over one correlated path law and one input-test prior. -/
noncomputable def lossGame (w : κ → ℝ) (v : ν → ℝ) : ℝ :=
  ∑ i, w i * (∑ j, v j * pathLoss paths inputs Θ i j)

theorem lossGame_swap (w : κ → ℝ) (v : ν → ℝ) :
    lossGame paths inputs Θ w v =
      ∑ j, v j * (∑ i, w i * pathLoss paths inputs Θ i j) := by
  simp only [lossGame, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [Nonempty κ] [Nonempty ν]

/-- An attained primal-dual certificate. The upper certificate is a
single law of complete paths, tested on every specified input. The lower
certificate is one prior on those inputs, tested on every retained path.
Both certify the same minimax loss. -/
theorem finite_test_optimal :
    ∃ w : κ → ℝ, w ∈ weights κ ∧
      ∃ v : ν → ℝ, v ∈ weights ν ∧
      ∃ c : ℝ,
        (∀ j, ∑ i, w i * pathLoss paths inputs Θ i j ≤ c) ∧
        (∀ i, c ≤ ∑ j, v j * pathLoss paths inputs Θ i j) := by
  classical
  let X := weights κ
  let Y := weights ν
  let f := lossGame paths inputs Θ
  have cx : Convex ℝ X := weights_convex
  have cy : Convex ℝ Y := weights_convex
  have xn : X.Nonempty := ⟨Pi.single (Classical.choice ‹Nonempty κ›) 1, weights_single _⟩
  have yn : Y.Nonempty := ⟨Pi.single (Classical.choice ‹Nonempty ν›) 1, weights_single _⟩
  have hfy (v : ν → ℝ) : Continuous (fun w ↦ f w v) := by
    unfold f lossGame
    fun_prop
  have hfx (w : κ → ℝ) : Continuous (f w) := by
    unfold f lossGame
    fun_prop
  have cv (v : ν → ℝ) : ConvexOn ℝ X (fun w ↦ f w v) := by
    refine ⟨cx, ?_⟩
    intro x _ z _ a b _ _ _
    apply le_of_eq
    simp only [f, lossGame, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have cc (w : κ → ℝ) : ConcaveOn ℝ Y (f w) := by
    refine ⟨cy, ?_⟩
    intro x _ z _ a b _ _ _
    apply le_of_eq
    simp only [f, lossGame_swap, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨w, hw, v, hv, hs⟩ := Sion.exists_isSaddlePointOn
    xn cx (weights_compact)
    (fun v _ ↦ (hfy v).continuousOn.lowerSemicontinuousOn)
    (fun v _ ↦ (cv v).quasiconvexOn)
    cy yn (weights_compact)
    (fun w _ ↦ (hfx w).continuousOn.upperSemicontinuousOn)
    (fun w _ ↦ (cc w).quasiconcaveOn)
  refine ⟨w, hw, v, hv, f w v, ?_, ?_⟩
  · intro j
    have hh := hs w hw (Pi.single j 1) (weights_single j)
    change f w (Pi.single j 1) ≤ f w v at hh
    simpa [f, lossGame_swap, Pi.single_apply, Finset.sum_ite_eq'] using hh
  · intro i
    have hh := hs (Pi.single i 1) (weights_single i) v hv
    change f w v ≤ f (Pi.single i 1) v at hh
    simpa [f, lossGame, Pi.single_apply, Finset.sum_ite_eq'] using hh

/-- Exact tolerance feasibility: one correlated path law covers each
specified input iff for every input-test prior some retained path covers
its average loss. This is a finite law-of-tests criterion, not a
per-input maximizer allowed to observe the input. -/
theorem correlated_feasible_iff (δ : ℝ) :
    (∃ w : κ → ℝ, w ∈ weights κ ∧
      ∀ j, ∑ i, w i * pathLoss paths inputs Θ i j ≤ δ) ↔
    (∀ v : ν → ℝ, v ∈ weights ν →
      ∃ i, ∑ j, v j * pathLoss paths inputs Θ i j ≤ δ) := by
  constructor
  · rintro ⟨w, hw, h⟩ v hv
    let m (i : κ) := ∑ j, v j * pathLoss paths inputs Θ i j
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      Finset.univ_nonempty (fun i ↦ -m i)
    have hmin (k : κ) : m i ≤ m k := by
      have hh := Finset.le_sup' (fun i ↦ -m i) (Finset.mem_univ k)
      rw [hi] at hh
      linarith only [hh]
    have hlow : m i ≤ lossGame paths inputs Θ w v := by
      calc
        m i = ∑ k, w k * m i := by rw [← Finset.sum_mul, hw.2, one_mul]
        _ ≤ ∑ k, w k * m k := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hmin k) (hw.1 k)
        _ = _ := rfl
    have hupp : lossGame paths inputs Θ w v ≤ δ := by
      rw [lossGame_swap]
      calc
        _ ≤ ∑ j, v j * δ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (h j) (hv.1 j)
        _ = δ := by rw [← Finset.sum_mul, hv.2, one_mul]
    exact ⟨i, hlow.trans hupp⟩
  · intro h
    obtain ⟨w, hw, v, hv, c, hc, h'⟩ := finite_test_optimal paths inputs Θ
    obtain ⟨i, hi⟩ := h v hv
    exact ⟨w, hw, fun j ↦ (hc j).trans ((h' i).trans hi)⟩

end HorizonPruning.Correlated
