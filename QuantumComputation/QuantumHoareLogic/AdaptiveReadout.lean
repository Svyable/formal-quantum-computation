/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.PreparedReadout

/-!
# Adaptive computational readout

After a computational-basis measurement, the recorded outcome can control the
next unitary. There is no second reset: the input to the next unitary is the
measured basis state. The exact two-stage Born weights therefore use a selected
column of the second unitary, not its zero column.

The fixed-control versus feedback example concerns a specified sequence of
measurements and unitary controls, not general quantum channels.
-/

@[expose] public section

open Operator QProg.Notation
open scoped Matrix

namespace PreparedReadout

variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- Apply a unitary and read its output without resetting the quantum state. -/
noncomputable def read (V : Unitary d) (res : Var) : QProg Var d :=
  .qSeq (.qAssign V) (.qMeasure res compMeasurement)

/-- The diagonal entry for input basis state `k` is the exact Born-weighted
continuation, even if the continuation depends on the resulting quantum state. -/
theorem wp_read_basis (V : Unitary d) (res : Var) (θ : CQAssertion (Store Var) d)
    (σ : Store Var) (k : Fin d) :
    ((wp (read V res) θ) σ).1.mat k k =
      ∑ j : Fin d, (Complex.normSq (V.val j k) : ℂ) *
        (θ (Store.subst σ res (↑j.val))).1.mat j j := by
  have hm : ((wp (.qMeasure res compMeasurement) θ) σ).1.mat =
      ∑ j : Fin d, (θ (Store.subst σ res (↑j.val))).1.mat j j • compProj j := by
    rw [wp, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
    change (compProj j)ᴴ * (θ (Store.subst σ res (↑j.val))).1.mat * compProj j = _
    rw [compProj_conjTranspose, compProj_mul_mul]
  simp only [read, wp_qSeq, wp_qAssign]
  rw [CQAssertion.qAssign_apply_mat, hm, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_compProj_mul_apply, Complex.normSq_eq_conj_mul_self]
  ring

/-- Dispatch on a native zero-indexed computational measurement outcome. -/
noncomputable def select (res : Var) (K : Fin d → QProg Var d) : QProg Var d :=
  applyIndexedProg (fun σ ↦ σ res)
    ((List.finRange d).map (fun i ↦ ((i.val : ℤ), K i)))

theorem wp_select (res : Var) (K : Fin d → QProg Var d) (θ : CQAssertion (Store Var) d)
    (σ : Store Var) (i : Fin d) (hi : σ res = (i.val : ℤ)) :
    wp (select res K) θ σ = wp (K i) θ σ := by
  have hf : Function.Injective (fun i : Fin d ↦ (i.val : ℤ)) := by
    intro a b h
    change (a.val : ℤ) = (b.val : ℤ) at h
    exact Fin.ext (by exact_mod_cast h)
  exact wp_applyIndexedProg _ hf K (fun τ ↦ τ res) (List.finRange d) i
    (List.mem_finRange i) θ σ hi

/-- First read a freshly prepared state, then choose the second unitary using
the recorded outcome, preserving the measured quantum state. -/
noncomputable def adaptive (U : Unitary d) (V : Fin d → Unitary d) (x y : Var) : QProg Var d :=
  .qSeq (run U x) (select x (fun i ↦ read (V i) y))

/-- Exact adaptive path formula for an arbitrary final CQ assertion. The
two register updates are in chronological order, so `x = y` is allowed. -/
theorem wp_adaptive (U : Unitary d) (V : Fin d → Unitary d) (x y : Var)
    (θ : CQAssertion (Store Var) d) (σ : Store Var) :
    ((wp (adaptive U V x y) θ) σ).1.mat =
      (∑ i : Fin d, (Complex.normSq (U.val i 0) : ℂ) *
        ∑ j : Fin d, (Complex.normSq ((V i).val j i) : ℂ) *
          (θ (Store.subst (Store.subst σ x (↑i.val)) y (↑j.val))).1.mat j j) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [adaptive, wp_qSeq, wp_readout]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wp_select x _ θ _ i (by simp [Store.subst]), wp_read_basis]

/-- Readout of a single target in the second measurement, with exact
probabilities and no conditioning/division by zero. -/
theorem wp_adaptive_target (U : Unitary d) (V : Fin d → Unitary d) (x y : Var)
    (target : Fin d) (σ : Store Var) :
    ((wp (adaptive U V x y)
      (fun τ ↦ Observable.ofProp (τ y = (target.val : ℤ)))) σ).1.mat =
      (∑ i : Fin d, (Complex.normSq (U.val i 0) : ℂ) *
        (Complex.normSq ((V i).val target i) : ℂ)) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [wp_adaptive]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single target]
  · simp [Store.subst, Observable.ofProp]
  · intro j _ hj
    simp [Store.subst, Observable.ofProp, Fin.val_inj, hj]
  · simp

/-- Feedback can send each measured basis state to any prescribed basis target
using only a permutation unitary selected by the actual observed outcome. -/
theorem wp_feedback_target (U : Unitary d) (x y : Var) (target : Fin d) (σ : Store Var) :
    ((wp (adaptive U (fun i ↦ permutationUnitary (Equiv.swap i target)) x y)
      (fun τ ↦ Observable.ofProp (τ y = (target.val : ℤ)))) σ).1.mat = 1 := by
  rw [wp_adaptive_target]
  have h (i : Fin d) : (permutationUnitary (Equiv.swap i target)).val target i = 1 := by
    have e := congrArg (fun v : Fin d → ℂ ↦ v target)
      (permutationUnitary_smul_col (Equiv.swap i target) i (1 : ℂ))
    simpa [Matrix.col] using e
  simp only [h, map_one, Complex.ofReal_one, mul_one]
  have e := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M 0 0)
    (Matrix.UnitaryGroup.star_mul_self U)
  have he : (∑ i : Fin d, (Complex.normSq (U.val i 0) : ℂ)) = 1 := by
    simpa [Complex.normSq_eq_conj_mul_self, Matrix.mul_apply, Matrix.star_apply] using e
  rw [he, one_smul]

variable {m : ℕ}

/-- In contrast, after uniformly distributed first outcomes, any single fixed
second unitary gives every target probability exactly `1 / 2^m`. No hidden
optimality assumption or restriction on the fixed unitary is used. -/
theorem wp_fixed_hadamard_target (V : Unitary (2 ^ m)) (x y : Var)
    (target : Fin (2 ^ m)) (σ : Store Var) :
    ((wp (adaptive hadamardUnitary (fun _ ↦ V) x y)
      (fun τ ↦ Observable.ofProp (τ y = (target.val : ℤ)))) σ).1.mat =
      ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) := by
  rw [wp_adaptive_target]
  congr 1
  have h (i : Fin (2 ^ m)) :
      Complex.normSq (hadamardUnitary.val i 0) = 1 / (2 ^ m : ℝ) := by
    change Complex.normSq (hadamardMatrix m i 0) = _
    rw [hadamardMatrix_apply_zero, map_div₀, map_one, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by positivity)]
  simp only [h, ← Finset.mul_sum]
  have hu : V.val * V.valᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact V.2.2
  have e := congrArg (fun M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ ↦ M target target) hu
  have he : (∑ i : Fin (2 ^ m), (Complex.normSq (V.val target i) : ℂ)) = 1 := by
    simpa [Complex.normSq_eq_conj_mul_self, Matrix.mul_apply, Matrix.star_apply, mul_comm] using e
  rw [he, mul_one]

end PreparedReadout
