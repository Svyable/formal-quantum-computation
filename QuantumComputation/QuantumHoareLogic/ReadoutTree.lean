/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.AdaptiveReadout

/-!
# Finite readout control trees

Every node applies a unitary to the current basis state, measures, and chooses
a child using the recorded result. Leaves stop without resetting. The tree may
have unequal branch depths, and the final postcondition depends on the full
classical store and final quantum observable.
-/

@[expose] public section

open Operator QProg.Notation
open scoped Matrix

namespace PreparedReadout

/-- A finite, possibly nonuniform-depth tree of native unitary readouts. -/
inductive Tree (Var : Type) (d : ℕ) where
  | leaf
  | node (U : Unitary d) (res : Var) (next : Fin d → Tree Var d)

namespace Tree

variable {Var : Type} [DecidableEq Var] {d : ℕ} [NeZero d]

/-- Native program obtained by dispatching on each measured result. -/
noncomputable def compile : Tree Var d → QProg Var d
  | .leaf => .skip
  | .node U res next => .qSeq (read U res) (select res (fun i ↦ compile (next i)))

/-- Exact branch value on a specified input basis state and classical store.
The final postcondition is not assumed to be a scalar observable. -/
noncomputable def value (θ : CQAssertion (Store Var) d) :
    Tree Var d → Store Var → Fin d → ℂ
  | .leaf, σ, k => (θ σ).1.mat k k
  | .node U res next, σ, k =>
    ∑ i : Fin d, (Complex.normSq (U.val i k) : ℂ) *
      value θ (next i) (Store.subst σ res (↑i.val)) i

/-- The recursively evaluated Born-weighted tree is exactly the diagonal
weakest precondition of the actual compiled QProg. -/
theorem wp_basis (T : Tree Var d) (θ : CQAssertion (Store Var) d) (σ : Store Var) (k : Fin d) :
    ((wp (compile T) θ) σ).1.mat k k = value θ T σ k := by
  induction T generalizing σ k with
  | leaf => rfl
  | node U res next ih =>
    rw [compile, wp_qSeq, wp_read_basis, value]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wp_select res _ θ _ i (by simp [Store.subst]), ih]

/-- A root reset makes the exact tree value a scalar multiple of the identity. -/
theorem wp_reset (T : Tree Var d) (θ : CQAssertion (Store Var) d) (σ : Store Var) :
    ((wp (.qSeq .qSet (compile T)) θ) σ).1.mat =
      value θ T σ 0 • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  simp only [wp_qSeq, wp_qSet, CQAssertion.qSet_apply_mat, wp_basis]

/-- The two-stage adaptive readout is the depth-two instance of the tree rule. -/
theorem wp_two_levels (U : Unitary d) (V : Fin d → Unitary d) (x y : Var)
    (θ : CQAssertion (Store Var) d) :
    wp (.qSeq .qSet (compile (.node U x (fun i ↦ .node (V i) y (fun _ ↦ .leaf))))) θ =
      wp (adaptive U V x y) θ := by
  funext σ
  apply Subtype.ext
  apply HermitianMat.ext
  rw [wp_reset, wp_adaptive]
  rfl

/-- Stop after the first observed target; otherwise rotate the recorded
basis state to the target and measure once again. Only actual observed
classical outcomes control stopping. -/
noncomputable def stopOn (U : Unitary d) (res : Var) (target : Fin d) : Tree Var d :=
  .node U res (fun i ↦ if i = target then .leaf
    else .node (permutationUnitary (Equiv.swap i target)) res (fun _ ↦ .leaf))

/-- An actual unequal-depth tree client. For every input preparation, the
specified target is recorded with certainty after at most two measurements,
and the target branch really stops after one. -/
theorem wp_stopOn_target (U : Unitary d) (res : Var) (target : Fin d) (σ : Store Var) :
    ((wp (.qSeq .qSet (compile (stopOn U res target)))
      (fun τ ↦ Observable.ofProp (τ res = (target.val : ℤ)))) σ).1.mat = 1 := by
  rw [wp_reset]
  let θ : CQAssertion (Store Var) d :=
    fun τ ↦ Observable.ofProp (τ res = (target.val : ℤ))
  have branch (i : Fin d) :
      value θ (if i = target then .leaf else
        .node (permutationUnitary (Equiv.swap i target)) res (fun _ ↦ .leaf))
        (Store.subst σ res (↑i.val)) i = 1 := by
    by_cases h : i = target
    · subst i
      simp [value, θ, Observable.ofProp, Store.subst]
    · rw [ite_eq_right h, value, Finset.sum_eq_single target]
      · have e := congrArg (fun v : Fin d → ℂ ↦ v target)
          (permutationUnitary_smul_col (Equiv.swap i target) i (1 : ℂ))
        have hentry : (permutationUnitary (Equiv.swap i target)).val target i = 1 := by
          simpa [Matrix.col] using e
        simp [value, θ, Observable.ofProp, Store.subst, hentry]
      · intro j _ hj
        simp [value, θ, Observable.ofProp, Store.subst, Fin.val_inj, hj]
      · simp
  change (value θ (stopOn U res target) σ 0) • (1 : Matrix (Fin d) (Fin d) ℂ) = 1
  rw [stopOn, value]
  simp only [branch, mul_one]
  have e := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M 0 0)
    (Matrix.UnitaryGroup.star_mul_self U)
  have he : (∑ i : Fin d, (Complex.normSq (U.val i 0) : ℂ)) = 1 := by
    simpa [Complex.normSq_eq_conj_mul_self, Matrix.mul_apply, Matrix.star_apply] using e
  rw [he, one_smul]

end Tree

end PreparedReadout
