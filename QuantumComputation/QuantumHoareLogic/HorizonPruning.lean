/-
Copyright 2026 Sven Hardy Benson
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.PruningTransport

/-! # Finite-horizon quantum program-menu pruning

At each stage the same menu covers the original program uniformly in every
continuation assertion, through a (continuation-dependent) common probability
mixture. A retained sequence exists for a specified initial CQ ensemble and
terminal assertion. Its error ledger charges the actual surviving trace at each
selected prefix. This is a finite sequence theorem, not an assertion about one
sequence for all inputs or a nonlinear infinite-horizon Bellman operator.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport QProg QMonad QMonad.Q
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning

/-- A stage's tolerance and retained program menu, with an exact uniform
continuation hypothesis. The witness weights may depend on the continuation. -/
structure Stage (Var : Type) (d : ℕ) (ι : Type*) [DecidableEq Var] [NeZero d] [Fintype ι] where
  /-- Original program to be replaced. -/
  original : QProg Var d
  /-- Finite retained menu of programs at this stage. -/
  retained : ι → QProg Var d
  /-- State-normalized additive tolerance. -/
  tolerance : ℝ
  /-- Tolerances are nonnegative. -/
  nonneg : 0 ≤ tolerance
  /-- Every continuation has a common-weight Loewner pruning witness. -/
  uniform : ∀ Θ : CQAssertion (Store Var) d, ∃ w : ι → ℝ,
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    StorewiseWitness (fun i ↦ wp (retained i) Θ) (wp original Θ) w tolerance

variable {Var : Type} {d : ℕ} {ι : Type*} [DecidableEq Var] [NeZero d]
variable [Fintype ι] [Nonempty ι]

/-- Exact weakest precondition of a finite list of actual programs. -/
noncomputable def sequenceWP : List (QProg Var d) → CQAssertion (Store Var) d →
    CQAssertion (Store Var) d
  | [], Θ => Θ
  | p :: ps, Θ => wp p (sequenceWP ps Θ)

/-- The all-input upper budget; the path-dependent ledger below is sharper. -/
noncomputable def budget : List (Stage Var d ι) → ℝ
  | [] => 0
  | s :: ss => s.tolerance + budget ss

omit [Nonempty ι] in
theorem budget_nonneg (ss : List (Stage Var d ι)) : 0 ≤ budget ss := by
  induction ss with
  | nil => simp [budget]
  | cons s ss ih => exact add_nonneg s.nonneg ih

/-- A retained path has exactly one chosen action per stage, by construction. -/
inductive ChoicePath : List (Stage Var d ι) → Type _
  | nil : ChoicePath []
  | cons {s : Stage Var d ι} {ss : List (Stage Var d ι)} :
      ι → ChoicePath ss → ChoicePath (s :: ss)

namespace ChoicePath

/-- Actual retained program list selected by a path. -/
def programs : {ss : List (Stage Var d ι)} → ChoicePath ss → List (QProg Var d)
  | _, .nil => []
  | _, .cons (s := s) i tail => s.retained i :: programs tail

/-- Exact charge along the retained path: each stage tolerance is multiplied
by the surviving trace at the input of that stage. -/
noncomputable def traceLedger :
    {ss : List (Stage Var d ι)} → ChoicePath ss → CQState (Store Var) d → ℝ
  | _, .nil, _ => 0
  | _, .cons (s := s) i tail, Δ =>
    s.tolerance * (Δ.trace : ℝ) + traceLedger tail ((interp (s.retained i)).toStateFun Δ)

omit [Nonempty ι] in
theorem traceLedger_le_budget {ss : List (Stage Var d ι)} (path : ChoicePath ss)
    (Δ : CQState (Store Var) d) : traceLedger path Δ ≤ (Δ.trace : ℝ) * budget ss := by
  induction path generalizing Δ with
  | nil => simp [traceLedger, budget]
  | @cons s ss i tail ih =>
    let Δ' := (interp (s.retained i)).toStateFun Δ
    have ht : (Δ'.trace : ℝ) ≤ Δ.trace :=
      NNReal.coe_le_coe.mpr ((interp (s.retained i)).trace_toStateFun_le Δ)
    have h := ih Δ'
    have hmul := mul_le_mul_of_nonneg_right ht (budget_nonneg ss)
    change s.tolerance * (Δ.trace : ℝ) + traceLedger tail Δ' ≤
      (Δ.trace : ℝ) * (s.tolerance + budget ss)
    rw [mul_add, mul_comm (Δ.trace : ℝ) s.tolerance]
    linarith only [h, hmul]

end ChoicePath

/-- For a specified continuation and initial ensemble, one retained action
does as well as the witness mixture. -/
theorem Stage.choose (s : Stage Var d ι) (Θ : CQAssertion (Store Var) d)
    (Δ : CQState (Store Var) d) :
    ∃ i, expect Δ (wp s.original Θ) ≤
      expect Δ (wp (s.retained i) Θ) + s.tolerance * (Δ.trace : ℝ) := by
  obtain ⟨w, hw, hsum, hdom⟩ := s.uniform Θ
  have h := common_loss (fun i ↦ wp (s.retained i) Θ) (wp s.original Θ)
    w hw hsum s.tolerance hdom Δ
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (fun i ↦ expect Δ (wp (s.retained i) Θ))
  change commonBest (fun i ↦ wp (s.retained i) Θ) Δ =
    expect Δ (wp (s.retained i) Θ) at hi
  rw [hi] at h
  exact ⟨i, h⟩

/-- Finite-horizon composition with an actual surviving-trace ledger. The
chosen retained sequence may depend on the known initial ensemble and terminal
assertion. The uniform continuation premise is essential, since the suffix
weakest precondition is a different assertion at every stage. -/
theorem finite_horizon (ss : List (Stage Var d ι)) (Δ : CQState (Store Var) d)
    (Θ : CQAssertion (Store Var) d) :
    ∃ path : ChoicePath ss,
      expect Δ (sequenceWP (ss.map Stage.original) Θ) ≤
        expect Δ (sequenceWP path.programs Θ) + path.traceLedger Δ := by
  induction ss generalizing Δ with
  | nil => exact ⟨.nil, by simp [sequenceWP, ChoicePath.programs, ChoicePath.traceLedger]⟩
  | cons s ss ih =>
    let suffix := sequenceWP (ss.map Stage.original) Θ
    obtain ⟨i, hi⟩ := s.choose suffix Δ
    let Δ' := (interp (s.retained i)).toStateFun Δ
    obtain ⟨tail, ht⟩ := ih Δ'
    refine ⟨.cons i tail, ?_⟩
    change expect Δ (wp s.original suffix) ≤
      expect Δ (wp (s.retained i) (sequenceWP tail.programs Θ)) +
        (s.tolerance * (Δ.trace : ℝ) + tail.traceLedger Δ')
    rw [expect_wp (s.retained i) Δ suffix] at hi
    rw [expect_wp (s.retained i) Δ (sequenceWP tail.programs Θ)]
    change expect Δ (wp s.original suffix) ≤
      expect Δ' (sequenceWP tail.programs Θ) +
        (s.tolerance * (Δ.trace : ℝ) + tail.traceLedger Δ')
    change expect Δ (wp s.original suffix) ≤
      expect Δ' suffix + s.tolerance * (Δ.trace : ℝ) at hi
    change expect Δ' suffix ≤ expect Δ' (sequenceWP tail.programs Θ) + tail.traceLedger Δ' at ht
    linarith only [hi, ht]

/-- Uniform scalar consequence. The actual path still exists and has the
sharper path-dependent ledger of the preceding theorem. -/
theorem finite_horizon_budget (ss : List (Stage Var d ι)) (Δ : CQState (Store Var) d)
    (Θ : CQAssertion (Store Var) d) :
    ∃ path : ChoicePath ss,
      expect Δ (sequenceWP (ss.map Stage.original) Θ) ≤
        expect Δ (sequenceWP path.programs Θ) + (Δ.trace : ℝ) * budget ss := by
  obtain ⟨path, hp⟩ := finite_horizon ss Δ Θ
  exact ⟨path, hp.trans (by linarith only [path.traceLedger_le_budget Δ])⟩

end HorizonPruning
