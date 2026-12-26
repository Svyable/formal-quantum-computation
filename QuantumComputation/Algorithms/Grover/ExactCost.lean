/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.Algorithms.Grover.SemanticCost

/-! # Exact continuation costs for compiled Grover trials

The coefficients describe costs of actual QProg continuations for every
subnormalized input, not costs conditional on already knowing the minimum.
-/

@[expose] public section

noncomputable section
namespace MultiSearch.ExactCost
open Operator ResourceCounting QProg QMonad QMonad.Q Control Finset
open scoped NNReal ENNReal Matrix MatrixOrder QHLExpectation

variable {D : ℕ} [NeZero D] {n b : ℕ} {z : Fin D}

/-- An input-independent cost per unit trace. -/
def CostFactor (C : CostModel D) (p : Code D) (c : ℝ≥0∞) : Prop :=
  ∀ Δ : CQState (Store Unit) D, expectedCost C p Δ = (Δ.trace : ℝ≥0∞) * c

/-- The test for a particular recorded measurement outcome. -/
def outcome (i : Fin n) (σ : Store Unit) : Prop := σ () = (i.val : ℤ)

instance (i : Fin n) : DecidablePred (outcome i) := fun _ => inferInstanceAs (Decidable (_ = _))

/-- Restricting a distinct outcome after excluding another outcome changes nothing. -/
theorem restrict_outcome (Δ : CQState (Store Unit) D) (i j : Fin n) (h : j ≠ i) :
    (Δ.restrict (¬ outcome i ·)).restrict (outcome j) = Δ.restrict (outcome j) := by
  apply Subtype.ext
  funext σ
  by_cases hj : outcome j σ
  · have hi : ¬ outcome i σ := by
      intro hi
      apply h
      apply Fin.ext
      have he : (j.val : ℤ) = i.val := hj.symm.trans hi
      exact_mod_cast he
    simp [CQState.restrict_coe, hj, hi]
  · simp [CQState.restrict_coe, hj]

/-- Exact resource cost of the existing classical outcome dispatcher. -/
theorem route_exact (C : CostModel D) (K : Fin n → Pack z b) (c : Fin n → ℝ≥0∞)
    (hc : ∀ i, CostFactor C (K i).code (c i))
    (l : List (Fin n)) (hl : l.Nodup) (Δ : CQState (Store Unit) D) :
    expectedCost C (route (fun i => (K i).code) l) Δ =
      ∑ i ∈ l.toFinset, ((Δ.restrict (outcome i)).trace : ℝ≥0∞) * c i := by
  classical
  induction l generalizing Δ with
  | nil => simp [route]
  | cons i l ih =>
    have hi := (List.nodup_cons.mp hl).1
    rw [route, expectedCost_qIf, hc i, ih (List.nodup_cons.mp hl).2]
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hi)]
    change _ = ((Δ.restrict (outcome i)).trace : ℝ≥0∞) * c i + _
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := by
      intro h
      subst j
      exact hi (by simpa using hj)
    rw [restrict_outcome Δ i j hji]

/-- Cost of a measurement plus the selected continuation, weighted by
the actual postmeasurement outcome traces. -/
theorem readout_exact (C : CostModel D) (μ : CompleteMeasurement D n)
    (K : Fin n → Pack z b) (c : Fin n → ℝ≥0∞)
    (hc : ∀ i, CostFactor C (K i).code (c i)) (Δ : CQState (Store Unit) D) :
    expectedCost C (readout μ K) Δ = (Δ.trace : ℝ≥0∞) * C.measurementCost μ.toMeasurement +
      ∑ i, ((((interp (.qMeasure () μ.toMeasurement)).toStateFun Δ).restrict
        (outcome i)).trace : ℝ≥0∞) * c i := by
  rw [readout, expectedCost_qSeq, expectedCost_qMeasure,
    route_exact C K c hc _ (List.nodup_finRange n)]
  simp

/-- Pulling an outcome observation back through a measurement gives its
Kraus effect (the square norm operator of that outcome). -/
theorem measure_outcome_mat (μ : CompleteMeasurement D n) (j : Fin n) (σ : Store Unit) :
    (wp (.qMeasure () μ.toMeasurement)
      (fun τ => Observable.ofProp (outcome j τ)) σ).1.mat = (μ.val j)ᴴ * μ.val j := by
  rw [wp_qMeasure, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
  rw [Finset.sum_eq_single j]
  · simp [HermitianMat.conj_apply_mat, CQAssertion.subst_apply, outcome,
      Observable.ofProp, Store.subst]
  · intro i _ hij
    have hji : j ≠ i := Ne.symm hij
    simp [HermitianMat.conj_apply_mat, CQAssertion.subst_apply, outcome,
      Observable.ofProp, Store.subst, Fin.val_inj, hij, hji]
  · simp

/-- Convert a scalar weakest-precondition matrix to the actual outcome trace. -/
theorem trace_of_scalar_event (p : Code D) (j : Fin n) (q : ℝ≥0)
    (h : ∀ σ, (wp p (fun τ => Observable.ofProp (outcome j τ)) σ).1.mat =
      (q : ℂ) • (1 : Operator D)) (Δ : CQState (Store Unit) D) :
    (((interp p).toStateFun Δ).restrict (outcome j)).trace = q * Δ.trace := by
  have he (σ : Store Unit) : (wp p (fun τ => Observable.ofProp (outcome j τ)) σ).1 =
      (q : ℝ) • ((⊤ : CQAssertion (Store Unit) D) σ).1 := by
    apply HermitianMat.ext
    simpa [HermitianMat.mat_smul] using h σ
  have hh := expect_eq_mul_of_apply_eq_smul Δ (q : ℝ) he
  rw [expect_wp, expect_ofProp, expect_top] at hh
  exact_mod_cast hh

/-- The actual lottery measurement gives equal trace to each outcome,
even for a subnormalized arbitrary quantum input. -/
theorem lottery_trace (hn : 0 < n) (i : Fin n) (Δ : CQState (Store Unit) D) :
    (((interp (.qMeasure () (lottery D n hn).toMeasurement)).toStateFun Δ).restrict
      (outcome i)).trace = (n : ℝ≥0)⁻¹ * Δ.trace := by
  apply trace_of_scalar_event
  intro σ
  rw [measure_outcome_mat]
  simp [lottery, uniform_sq]

/-- Exact cost of choosing one continuation uniformly.
Includes the lottery measurement itself under the chosen cost model. -/
theorem choose_exact (C : CostModel D) (hn : 0 < n) (K : Fin n → Pack z b)
    (c : Fin n → ℝ≥0∞) (hc : ∀ i, CostFactor C (K i).code (c i)) :
    CostFactor C (choose hn K).code
      (C.measurementCost (lottery D n hn).toMeasurement +
        ∑ i, ((n : ℝ≥0)⁻¹ : ℝ≥0∞) * c i) := by
  intro Δ
  change expectedCost C (readout (lottery D n hn) K) Δ = _
  rw [readout_exact C _ K c hc]
  simp only [lottery_trace hn, ENNReal.coe_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {m : ℕ}
local notation "d" => 2 ^ m

/-- The actual reset, Grover iterates and computational-basis measurement. -/
def measuredTrial (S : Finset (Fin d)) (t : ℕ) : Code d :=
  .qSeq .qSet (.qSeq (gates S t) (.qMeasure () compCompleteMeasurement.toMeasurement))

theorem measured_event_mat (S : Finset (Fin d)) (t : ℕ) (j : Fin d) (σ : Store Unit) :
    (wp (measuredTrial S t) (fun τ => Observable.ofProp (outcome j τ)) σ).1.mat =
      (born S t j : ℂ) • (1 : Operator d) := by
  unfold measuredTrial
  rw [wp_qSeq, wp_qSeq, wp_qSet, gates_wp, CQAssertion.qSet_apply_mat,
    CQAssertion.qAssign_apply_mat, measure_outcome_mat]
  congr 1
  change ((circuit S t).valᴴ * ((compProj j)ᴴ * compProj j) * (circuit S t).val) 0 0 = _
  rw [compProj_conjTranspose, compProj_mul_self, born, Complex.normSq_eq_conj_mul_self]
  simp [compProj, Matrix.mul_apply, Matrix.single_apply, ite_and]

/-- Actual outcome trace is exactly the Born mass times input trace. -/
theorem measured_trace (S : Finset (Fin d)) (t : ℕ) (j : Fin d)
    (Δ : CQState (Store Unit) d) :
    (((interp (measuredTrial S t)).toStateFun Δ).restrict (outcome j)).trace =
      (⟨born S t j, Complex.normSq_nonneg _⟩ : ℝ≥0) * Δ.trace := by
  apply trace_of_scalar_event
  intro σ
  exact measured_event_mat S t j σ

end MultiSearch.ExactCost
end
