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

omit [NeZero D] in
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
    change ↑((Δ.restrict (¬ outcome i ·)).restrict (outcome j)).trace * c j = _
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
  · simp [HermitianMat.conj_apply_mat, outcome, Observable.ofProp, Store.subst]
  · intro i _ hij
    simp [outcome, Observable.ofProp, Store.subst, Fin.val_inj, hij]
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
  rw [ENNReal.coe_inv (by positivity : (n : ℝ≥0) ≠ 0)]
  ring

variable {m : ℕ}
local notation "d" => 2 ^ m
variable {z : Fin (2 ^ m)}

/-- Born mass as a nonnegative real. -/
def bornWeight (S : Finset (Fin d)) (t : ℕ) (j : Fin d) : ℝ≥0 :=
  ⟨born S t j, Complex.normSq_nonneg _⟩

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
      bornWeight S t j * Δ.trace := by
  apply trace_of_scalar_event
  intro σ
  exact measured_event_mat S t j σ

/-- Exact comparison charge of a fresh trial and its measured continuation.
The query model counts every mark and classical assignment, but neither
the fresh reset nor the computational measurement, for more than one item. -/
theorem draw_exact (S : Finset (Fin d)) (hd : 1 < d) (t : ℕ)
    (K : Fin d → Pack z b) (c : Fin d → ℝ≥0∞)
    (hc : ∀ i, CostFactor (Control.queries m) (K i).code (c i)) :
    CostFactor (Control.queries m) (draw S t K)
      (t + ∑ i, (bornWeight S t i : ℝ≥0∞) * c i) := by
  intro Δ
  let E := (interp (gates S t)).toStateFun ((interp .qSet).toStateFun Δ)
  let F := Q.toStateFun (interp (.qMeasure () compCompleteMeasurement.toMeasurement)) E
  have he (i : Fin d) : (F.restrict (outcome i)).trace = bornWeight S t i * Δ.trace := by
    simpa only [measuredTrial, interp_qSeq, Q.toStateFun_bind, F, E] using
      measured_trace S t i Δ
  rw [draw, expectedCost_qSeq, expectedCost_qSeq, expectedCost_qSet,
    Semantic.counted_gates S hd, readout_exact _ _ K c hc]
  change (Δ.trace : ℝ≥0∞) * 0 +
    ((((interp (.qSet : Code d)).toStateFun Δ).trace : ℝ≥0∞) * t +
      ((E.trace : ℝ≥0∞) * 0 + ∑ i, ((F.restrict (outcome i)).trace : ℝ≥0∞) * c i)) = _
  simp only [mul_zero, zero_add, Lossless.qSet.trace_eq]
  simp only [he, ENNReal.coe_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A classical verification assignment costs one, on successful and failed trials alike. -/
theorem verify_exact (p : Prop) [Decidable p] (Y N : Pack z b) (y n : ℝ≥0∞)
    (hy : CostFactor (Control.queries m) Y.code y)
    (hn : CostFactor (Control.queries m) N.code n) :
    CostFactor (Control.queries m) (verify p Y N).code (1 + if p then y else n) := by
  intro Δ
  change expectedCost (Control.queries m)
    (.qSeq (.assign () (fun _ => if p then 1 else 0))
      (.qIf (fun σ => σ () = 1) Y.code N.code)) Δ = _
  rw [expectedCost_qSeq, expectedCost_assign, expectedCost_qIf, hy, hn,
    interp_assign, Q.toStateFun_assign]
  by_cases hp : p <;>
    simp [Control.queries, CQState.restrict_assign, Store.subst, hp, mul_add]

/-- Charges of an actually executed randomized-length probe. -/
def trialLedger (S : Finset (Fin d)) (t : ℕ) (Y : Fin d → ℝ≥0∞) (N : ℝ≥0∞) :
    ℝ≥0∞ :=
  t + ∑ i, (bornWeight S t i : ℝ≥0∞) *
    (1 + if i ∈ S then Y i else N)

/-- One attempt flips the coin, samples length if needed, verifies, and
runs exactly one continuation. The lottery and measurements are free in
this particular query model. -/
def attemptLedger (S : Finset (Fin d)) (M : ℕ) (Y : Fin d → ℝ≥0∞) (N : ℝ≥0∞) :
    ℝ≥0∞ :=
  ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) * trialLedger S 0 Y N +
    ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) * ∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) *
      trialLedger S t.val Y N

theorem attempt_exact (S : Finset (Fin d)) (hd : 1 < d) (M : ℕ) (hm : 0 < M)
    (Y : Fin d → Pack z b) (N : Pack z b) (y : Fin d → ℝ≥0∞) (n : ℝ≥0∞)
    (hy : ∀ i, CostFactor (Control.queries m) (Y i).code (y i))
    (hn : CostFactor (Control.queries m) N.code n) :
    CostFactor (Control.queries m) (attempt S M hm Y N).code (attemptLedger S M y n) := by
  let K := fun i => verify (i ∈ S) (Y i) N
  have hk (i : Fin d) : CostFactor (Control.queries m) (K i).code
      (1 + if i ∈ S then y i else n) := verify_exact _ _ _ _ _ (hy i) hn
  have ht (t : ℕ) : CostFactor (Control.queries m) (runTrial S t K).code
      (trialLedger S t y n) := draw_exact S hd t K _ hk
  let L := choose hm (fun i => widen (runTrial S i.val K)
    (show 3 + 2 * i.val + (1 + b) ≤ 2 + 2 * M + b by omega))
  let R := widen (runTrial S 0 K)
    (show 3 + 2 * 0 + (1 + b) ≤ 1 + (2 + 2 * M + b) by omega)
  have hl : CostFactor (Control.queries m) L.code
      (∑ i : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * trialLedger S i.val y n) := by
    have hh := choose_exact (Control.queries m) hm
      (fun i => widen (runTrial S i.val K)
        (show 3 + 2 * i.val + (1 + b) ≤ 2 + 2 * M + b by omega))
      (fun i => trialLedger S i.val y n) (fun i => ht i.val)
    simpa [L, Control.queries] using hh
  let X : Fin 2 → Pack z (1 + (2 + 2 * M + b)) := fun i =>
    if i = 0 then R else L
  let a : Fin 2 → ℝ≥0∞ := fun i =>
    if i = 0 then trialLedger S 0 y n else
      ∑ j : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * trialLedger S j.val y n
  have ha (i : Fin 2) : CostFactor (Control.queries m) (X i).code (a i) := by
    by_cases hi : i = 0
    · simpa [X, a, hi, R, widen] using ht 0
    · simpa [X, a, hi] using hl
  have h := choose_exact (Control.queries m) (by decide : 0 < 2) X a ha
  change CostFactor (Control.queries m) (choose (by decide : 0 < 2) X).code _
  simpa [Control.queries, attemptLedger, Fin.sum_univ_two, a] using h

/-- Exact block ledger. Each failure pays its own attempted trial; a
successful trial immediately leaves the block for the chosen continuation. -/
def blockLedger (S : Finset (Fin d)) (M : ℕ) (Y : Fin d → ℝ≥0∞) (N : ℝ≥0∞) :
    ℕ → ℝ≥0∞
  | 0 => N
  | l + 1 => attemptLedger S M Y (blockLedger S M Y N l)

theorem block_exact (S : Finset (Fin d)) (hd : 1 < d) (M : ℕ) (hm : 0 < M)
    (Y : Fin d → Pack z b) (N : Pack z b) (y : Fin d → ℝ≥0∞) (n : ℝ≥0∞)
    (hy : ∀ i, CostFactor (Control.queries m) (Y i).code (y i))
    (hn : CostFactor (Control.queries m) N.code n) (l : ℕ) :
    CostFactor (Control.queries m) (block S M hm Y N l).code (blockLedger S M y n l) := by
  induction l with
  | zero => exact hn
  | succ l ih =>
    exact attempt_exact S hd M hm
      (fun i => widen (Y i) (show b ≤ l * (6 * M) + b by omega))
      (block S M hm Y N l) y (blockLedger S M y n l) hy ih

/-- Exact finite-budget cost recurrence for the actual compiled controller.
Even if the incumbent is optimal, the controller does not know that fact
and still pays when a block fits. Only the guard on remaining budget and
the unroll horizon can terminate, then the terminal write costs one. -/
def loopLedger (rank : Fin d ≃ Fin d) : ℕ → ℕ → ℕ → Fin d → ℝ≥0∞
  | 0, _, _, _ => 1
  | t + 1, r, M, i =>
    if 8 * M ≤ r then
      blockLedger (better rank (rank i).val) M
        (loopLedger rank t (r - 8 * M) 1)
        (loopLedger rank t (r - 8 * M) (2 * M) i) 8
    else 1

/-- The terminal output write contributes one comparison-model charge. -/
theorem finish_exact (a i : Fin d) :
    CostFactor (Control.queries m) (finish a i).code 1 := by
  intro Δ
  simp [finish, Control.queries]

theorem loop_exact (rank : Fin d ≃ Fin d) (hd : 1 < d) (t : ℕ) :
    ∀ r M (hm : 0 < M) (i : Fin d),
      CostFactor (Control.queries m) (loop rank t r M hm i).code
        (loopLedger rank t r M i) := by
  induction t with
  | zero =>
    intro r M hm i
    exact finish_exact (optimum rank) i
  | succ t ih =>
    intro r M hm i
    rw [loop, loopLedger]
    split
    next h =>
      exact block_exact _ hd M hm
        (loop rank t (r - 8 * M) 1 (by decide))
        (loop rank t (r - 8 * M) (2 * M) (by omega) i)
        (loopLedger rank t (r - 8 * M) 1)
        (loopLedger rank t (r - 8 * M) (2 * M) i)
        (ih _ 1 (by decide)) (ih _ _ (by omega) i) 8
    next h => exact finish_exact (optimum rank) i

/-- The exact semantic expected comparison cost of the finite compiled
minimum finder, including failed trials and the final output write.
The initial uniform draw is free in the comparison model. -/
theorem search_exact (rank : Fin d ≃ Fin d) (hd : 1 < d) (B : ℕ)
    (Δ : CQState (Store Unit) d) :
    expectedCost (Control.queries m) (search rank B).code Δ =
      (Δ.trace : ℝ≥0∞) *
        ∑ i : Fin d, ((d : ℝ≥0)⁻¹ : ℝ≥0∞) * loopLedger rank B B 1 i := by
  have h := choose_exact (Control.queries m) (by positivity : 0 < d)
    (loop rank B B 1 (by decide)) (loopLedger rank B B 1)
    (loop_exact rank hd B B 1 (by decide))
  simpa [search, Control.queries, CostFactor] using h Δ

/-- The actual Born weights form a probability law. -/
theorem bornWeight_sum (S : Finset (Fin d)) (t : ℕ) :
    ∑ i, (bornWeight S t i : ℝ≥0∞) = 1 := by
  have h : ∑ i, bornWeight S t i = 1 := by
    have hh : ∑ i, (bornWeight S t i : ℝ) = 1 := normalized S t
    exact_mod_cast hh
  exact_mod_cast h

/-- Uniform weights sum to one for a nonempty finite choice. -/
theorem uniformWeight_sum (M : ℕ) (hm : 0 < M) :
    ∑ _i : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) = 1 := by
  have h : (∑ _i : Fin M, (M : ℝ≥0)⁻¹) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, Nat.ne_of_gt hm]
  have hh := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
  simpa only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_one,
    ENNReal.coe_inv (by positivity : (M : ℝ≥0) ≠ 0)] using hh

private theorem half_sum :
    ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) + ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) = 1 := by
  have h : (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ = 1 := by norm_num
  have hh := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
  simpa only [ENNReal.coe_add, ENNReal.coe_one,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)] using hh

theorem trialLedger_le (S : Finset (Fin d)) (t : ℕ) (Y : Fin d → ℝ≥0∞) (N B : ℝ≥0∞)
    (hy : ∀ i, Y i ≤ B) (hn : N ≤ B) :
    trialLedger S t Y N ≤ t + (1+B) := by
  unfold trialLedger
  calc
    _ ≤ t + ∑ i, (bornWeight S t i : ℝ≥0∞) * (1+B) := by
      gcongr with i _
      split
      · exact hy i
      · exact hn
    _ = _ := by rw [← Finset.sum_mul, bornWeight_sum, one_mul]

theorem attemptLedger_le (S : Finset (Fin d)) (M : ℕ) (hm : 0 < M)
    (Y : Fin d → ℝ≥0∞) (N B : ℝ≥0∞) (hy : ∀ i, Y i ≤ B) (hn : N ≤ B) :
    attemptLedger S M Y N ≤ (M : ℝ≥0∞) + B := by
  have h (t : ℕ) (ht : t < M) : trialLedger S t Y N ≤ (M : ℝ≥0∞) + B := by
    apply (trialLedger_le S t Y N B hy hn).trans
    rw [← add_assoc, ← Nat.cast_one, ← Nat.cast_add]
    gcongr
    exact_mod_cast Nat.succ_le_of_lt ht
  have hs : (∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * trialLedger S t.val Y N) ≤
      (M : ℝ≥0∞) + B := by
    calc
      _ ≤ ∑ _t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((M : ℝ≥0∞) + B) :=
        Finset.sum_le_sum fun i _ => by gcongr; exact h i.val i.isLt
      _ = _ := by rw [← Finset.sum_mul, uniformWeight_sum M hm, one_mul]
  unfold attemptLedger
  calc
    _ ≤ ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) * ((M : ℝ≥0∞) + B) +
        ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) * ((M : ℝ≥0∞) + B) :=
      by
        gcongr
        exact h 0 hm
    _ = _ := by
      rw [← add_mul, half_sum, one_mul]

theorem blockLedger_le (S : Finset (Fin d)) (M : ℕ) (hm : 0 < M)
    (Y : Fin d → ℝ≥0∞) (N B : ℝ≥0∞) (hy : ∀ i, Y i ≤ B) (hn : N ≤ B)
    (l : ℕ) : blockLedger S M Y N l ≤ (l * M : ℕ) + B := by
  induction l with
  | zero => simpa [blockLedger] using hn
  | succ l ih =>
    rw [blockLedger]
    have hy' (i : Fin d) : Y i ≤ ((l * M : ℕ) : ℝ≥0∞) + B :=
      (hy i).trans (le_add_of_nonneg_left (by positivity))
    apply (attemptLedger_le S M hm Y _ _ hy' ih).trans
    rw [Nat.succ_mul]
    push_cast
    ring_nf
    exact le_rfl

/-- The actual reserve pays for every executed attempt and final write,
without any unobservable early termination at the true minimum. -/
theorem loopLedger_budget (rank : Fin d ≃ Fin d) (t : ℕ) :
    ∀ r M, 0 < M → ∀ i, loopLedger rank t r M i ≤ (r : ℝ≥0∞) + 1 := by
  induction t with
  | zero => intro r M hm i; simp [loopLedger]
  | succ t ih =>
    intro r M hm i
    rw [loopLedger]
    split
    next h =>
      have hs := blockLedger_le (better rank (rank i).val) M hm
        (loopLedger rank t (r - 8 * M) 1)
        (loopLedger rank t (r - 8 * M) (2 * M) i) ((↑(r - 8 * M) : ℝ≥0∞) + 1)
        (ih _ 1 (by decide)) (ih _ _ (by omega) i) 8
      apply hs.trans
      rw [← add_assoc, ← Nat.cast_add, show 8 * M + (r - 8 * M) = r by omega]
    next h => simp

/-- A sharper expected comparison-budget theorem for the compiled program,
distinct from the earlier total-primitive bound. -/
theorem search_query_budget (rank : Fin d ≃ Fin d) (hd : 1 < d) (B : ℕ)
    (Δ : CQState (Store Unit) d) :
    expectedCost (Control.queries m) (search rank B).code Δ ≤
      (Δ.trace : ℝ≥0∞) * ((B : ℝ≥0∞) + 1) := by
  rw [search_exact rank hd B]
  gcongr
  calc
    _ ≤ ∑ _i : Fin d, ((d : ℝ≥0)⁻¹ : ℝ≥0∞) * ((B : ℝ≥0∞) + 1) :=
      Finset.sum_le_sum fun i _ => by
        gcongr
        exact loopLedger_budget rank B B 1 (by decide) i
    _ = _ := by
      rw [← Finset.sum_mul]
      calc
        _ = 1 * ((B : ℝ≥0∞) + 1) := by
          congr 1
          simpa [ENNReal.coe_inv (by positivity : ((2 ^ m : ℕ) : ℝ≥0) ≠ 0)] using
            uniformWeight_sum d (by positivity)
        _ = _ := one_mul _

/-- The original finite-error controller's comparison cost has constant 480
rather than its broader total-primitive budget's constant 2888. -/
theorem program_query_budget (rank : Fin d ≃ Fin d) (hd : 1 < d)
    (Δ : CQState (Store Unit) d) :
    expectedCost (Control.queries m) (program rank) Δ ≤
      (Δ.trace : ℝ≥0∞) * ((limit m : ℝ≥0∞) + 1) :=
  search_query_budget rank hd (limit m) Δ

/-- In an empty target set with window one, an executed attempt still
costs one verification, and runs the failure continuation. -/
theorem empty_attempt_one (Y : Fin d → ℝ≥0∞) (N : ℝ≥0∞) :
    attemptLedger (∅ : Finset (Fin d)) 1 Y N = 1 + N := by
  have h : trialLedger (∅ : Finset (Fin d)) 0 Y N = 1 + N := by
    simp [trialLedger, ← Finset.sum_mul, bornWeight_sum]
  simp only [attemptLedger, Fin.sum_univ_one, Fin.val_zero, Nat.cast_one, inv_one,
    ENNReal.coe_one, one_mul, h]
  rw [← add_mul, half_sum, one_mul]

theorem empty_block_one (Y : Fin d → ℝ≥0∞) (N : ℝ≥0∞) (l : ℕ) :
    blockLedger (∅ : Finset (Fin d)) 1 Y N l = (l : ℝ≥0∞) + N := by
  induction l with
  | zero => simp [blockLedger]
  | succ l ih =>
    rw [blockLedger, empty_attempt_one, ih, Nat.cast_succ]
    ring

/-- A known-to-the-mathematician optimum is not a stopping oracle.
One funded block of eight unit-window attempts costs eight checks
and the terminal write, even at the true minimum. -/
theorem optimum_one_block_cost (rank : Fin d ≃ Fin d) (hd : 1 < d)
    (Δ : CQState (Store Unit) d) :
    expectedCost (Control.queries m) (loop rank 1 8 1 (by decide) (optimum rank)).code Δ =
      (Δ.trace : ℝ≥0∞) * 9 := by
  rw [loop_exact rank hd 1 8 1 (by decide) (optimum rank) Δ]
  simp only [loopLedger, optimum, Equiv.apply_symm_apply, Fin.val_zero]
  norm_num
  rw [show better rank 0 = ∅ by simp [better], empty_block_one]
  norm_num [loopLedger]

end MultiSearch.ExactCost
end
