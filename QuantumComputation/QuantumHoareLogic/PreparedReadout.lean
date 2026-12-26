/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.Primitives.Measure
public import QuantumComputation.Primitives.Hadamard
public import QuantumComputation.Primitives.Phase
public import QuantumComputation.QuantumHoareLogic.WP

/-!
# Prepared computational readout

The weakest precondition of reset, unitary preparation and computational-basis
readout is an exact Born-weighted average of the outcome-dependent diagonal
entries of the continuation effect. This gives a native interface between a
circuit column and a classical outcome continuation.
-/

@[expose] public section

open Operator QProg.Notation
open scoped Matrix

namespace PreparedReadout

variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- Reset, apply a unitary and measure in the computational basis. -/
noncomputable def run (U : Unitary d) (res : Var) : QProg Var d :=
  .qSeq .qSet (.qSeq (.qAssign U) (.qMeasure res compMeasurement))

/-- The continuation may depend on the observed classical outcome and the
measured quantum state. Only the selected diagonal entry survives. The
identity is valid even for outcomes of zero probability. -/
theorem wp_readout (U : Unitary d) (res : Var) (θ : CQAssertion (Store Var) d)
    (σ : Store Var) :
    ((wp (run U res) θ) σ).1.mat =
      (∑ i : Fin d, (Complex.normSq (U.val i 0) : ℂ) *
        (θ (Store.subst σ res (↑i.val))).1.mat i i) •
        (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hm : ((wp (.qMeasure res compMeasurement) θ) σ).1.mat =
      ∑ i : Fin d, (θ (Store.subst σ res (↑i.val))).1.mat i i • compProj i := by
    rw [wp, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
    change (compProj i)ᴴ * (θ (Store.subst σ res (↑i.val))).1.mat * compProj i = _
    rw [compProj_conjTranspose, compProj_mul_mul]
  simp only [run, wp_qSeq, wp_qSet, wp_qAssign]
  rw [CQAssertion.qSet_apply_mat, CQAssertion.qAssign_apply_mat, hm,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_compProj_mul_apply, Complex.normSq_eq_conj_mul_self]
  ring

/-- A nonconstant classical continuation: accept exactly one recorded outcome. -/
theorem wp_target (U : Unitary d) (res : Var) (j : Fin d) (σ : Store Var) :
    ((wp (run U res) (fun τ ↦ Observable.ofProp (τ res = (j.val : ℤ)))) σ).1.mat =
      (Complex.normSq (U.val j 0) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [wp_readout]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [Store.subst, Observable.ofProp]
  · intro i _ hij
    simp [Store.subst, Observable.ofProp, Fin.val_inj, hij]
  · simp

/-- A reset with the identity preparation makes every nonzero output impossible. -/
theorem wp_identity_zero (res : Var) (j : Fin d) (hj : j ≠ 0) (σ : Store Var) :
    ((wp (run (1 : Unitary d) res)
      (fun τ ↦ Observable.ofProp (τ res = (j.val : ℤ)))) σ).1.mat = 0 := by
  rw [wp_target]
  simp [hj]

/-- Any two preparations with equal basis probabilities agree against every
continuation after this fixed measurement. This does not assert equivalence
before the measurement or for different measurement bases. -/
theorem wp_eq_of_column_mass_eq (U V : Unitary d)
    (h : ∀ i, Complex.normSq (U.val i 0) = Complex.normSq (V.val i 0))
    (res : Var) (θ : CQAssertion (Store Var) d) :
    wp (run U res) θ = wp (run V res) θ := by
  funext σ
  apply Subtype.ext
  apply HermitianMat.ext
  rw [wp_readout, wp_readout]
  simp_rw [h]

/-- An arbitrary diagonal phase applied immediately before the readout changes
no outcome probabilities, including when some outcomes are impossible. -/
theorem wp_diagonal_phase (U : Unitary d) (f : Fin d → ℝ)
    (res : Var) (θ : CQAssertion (Store Var) d) :
    wp (run (diagPhaseUnitary f * U) res) θ = wp (run U res) θ := by
  apply wp_eq_of_column_mass_eq
  intro i
  change Complex.normSq ((diagPhaseMatrix f * U.val) i 0) = _
  rw [diagPhaseMatrix, Matrix.diagonal_mul, map_mul]
  have h : Complex.normSq (Complex.exp (2 * Real.pi * Complex.I * (f i : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp [Complex.mul_re]
  rw [h, one_mul]

variable {m : ℕ}

/-- The actual Hadamard preparation gives every specified outcome exact
probability `1 / 2^m`. At one qubit this is a nonconstant accept/reject
continuation with payoff exactly one half, for every input store. -/
theorem wp_hadamard_target (res : Var) (j : Fin (2 ^ m)) (σ : Store Var) :
    ((wp (run hadamardUnitary res)
      (fun τ ↦ Observable.ofProp (τ res = (j.val : ℤ)))) σ).1.mat =
      (1 / ((2 ^ m : ℕ) : ℂ)) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) := by
  rw [wp_target]
  congr 1
  change (Complex.normSq (hadamardMatrix m j 0) : ℂ) = _
  rw [hadamardMatrix_apply_zero, map_div₀, map_one, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by positivity), Complex.ofReal_div, Complex.ofReal_one]
  push_cast

end PreparedReadout
