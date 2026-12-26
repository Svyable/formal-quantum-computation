module

public import QuantumComputation.Algorithms.Grover.Amplitude
public import QuantumComputation.Algorithms.Grover.Cost
public import QuantumComputation.Algorithms.Grover.Stopping

/-!
# Semantic oracle costs for rank descent

Specialize the compiled threshold circuit to the library oracle counter.
The count-aware schedule uses the number of marked items to choose its length.
The adaptive schedule below uses only the window. Hitting costs stop at first
arrival in the analysis, without testing the incumbent for optimality.
-/

@[expose] public section

noncomputable section
namespace MultiSearch.Semantic
open Operator ResourceCounting QProg Control Finset
open scoped NNReal ENNReal
variable {m : ℕ}
local notation "d" => 2 ^ m

theorem singleton (x : Fin d) : mark {x} = Grover.oracleUnitary x := by
  apply Subtype.ext
  simp [mark, Grover.oracleUnitary, Grover.oracleMatrix]

lemma distinguish (S : Finset (Fin d)) (hd : 1 < (d : ℕ)) :
    hadamardUnitary ≠ mark S ∧ Grover.diffuserUnitary ≠ mark S := by
  let i : Fin d := ⟨1, hd⟩
  have hi : i ≠ 0 := by simp [i, Fin.ext_iff]
  have hz : (mark S).val i 0 = 0 := Matrix.diagonal_apply_ne _ hi
  constructor
  · intro h
    rw [← h] at hz
    change hadamardMatrix m i 0 = 0 at hz
    rw [hadamardMatrix_apply_zero] at hz
    norm_num at hz
  · intro h
    rw [← h] at hz
    change Grover.diffuserMatrix i 0 = 0 at hz
    simp [Grover.diffuserMatrix, hi] at hz

theorem phase_cost (S : Finset (Fin d)) (hd : 1 < (d : ℕ)) (t : ℕ)
    (Δ : CQState (Store Unit) d) :
    expectedCost (oracleCalls (mark S)) (gates S t) Δ = Δ.trace * t := by
  obtain ⟨hh, hdif⟩ := distinguish S hd
  induction t with
  | zero => simp [gates, oracleCalls_unitaryCost_of_ne hh]
  | succ t ih =>
    simp only [gates, expectedCost_qSeq, expectedCost_qAssign, ih, (gates_loss S t).trace_eq,
      oracleCalls_unitaryCost_self, oracleCalls_unitaryCost_of_ne hdif]
    push_cast
    ring

theorem agrees_grover (x : Fin d) (t : ℕ) (Δ : CQState (Store Unit) d) :
    expectedCost (oracleCalls (mark {x})) (gates {x} t) Δ =
      expectedCost (oracleCalls (Grover.oracleUnitary x)) (Grover.groverAlgo () () t x) Δ := by
  rw [Grover.expectedCost_groverAlgo_oracleCalls]
  induction t with
  | zero =>
    simp [gates, singleton,
      oracleCalls_unitaryCost_of_ne (Grover.hadamardUnitary_ne_oracleUnitary x)]
  | succ t ih =>
    have h : Grover.diffuserUnitary ≠ mark {x} := by
      rw [singleton]
      exact Grover.diffuserUnitary_ne_oracleUnitary x
    simp only [gates, expectedCost_qSeq, expectedCost_qAssign, ih, (gates_loss {x} t).trace_eq,
      oracleCalls_unitaryCost_self, oracleCalls_unitaryCost_of_ne h]
    push_cast
    ring

/-- One measured trial with a classical membership test. The output register
holds the verification bit. The threshold is fixed throughout this trial. -/
def probe (S : Finset (Fin d)) (t : ℕ) : Code d :=
  .qSeq .qSet (.qSeq (gates S t) (.qSeq (.qMeasure () compCompleteMeasurement.toMeasurement)
    (.assign () (fun σ => if ∃ i ∈ S, σ () = (i.val : ℤ) then 1 else 0))))

lemma counted_gates (S : Finset (Fin d)) (hd : 1 < (d : ℕ)) (t : ℕ)
    (Δ : CQState (Store Unit) d) :
    expectedCost (Control.queries m) (gates S t) Δ = Δ.trace * t := by
  have hh : (Control.queries m).unitaryCost hadamardUnitary = 0 := by
    simp [Control.queries, fun T => (distinguish T hd).1]
  have hf : (Control.queries m).unitaryCost Grover.diffuserUnitary = 0 := by
    simp [Control.queries, fun T => (distinguish T hd).2]
  induction t with
  | zero => simp [gates, hh]
  | succ t ih =>
    simp only [gates, expectedCost_qSeq, expectedCost_qAssign, ih, (gates_loss S t).trace_eq,
      queries_mark, hf]
    push_cast
    ring

theorem probe_cost (S : Finset (Fin d)) (hd : 1 < (d : ℕ)) (t : ℕ)
    (Δ : CQState (Store Unit) d) :
    expectedCost (Control.queries m) (probe S t) Δ = Δ.trace * (t + 1 : ℝ≥0∞) := by
  simp only [probe, expectedCost_qSeq, expectedCost_qSet, expectedCost_qMeasure,
    expectedCost_assign, counted_gates S hd,
    (Lossless.qMeasure () compCompleteMeasurement).trace_eq,
    (gates_loss S t).trace_eq, Lossless.qSet.trace_eq]
  simp [Control.queries, mul_add]

/-- Expected comparison queries of a freshly initialized probe. -/
def price (Δ : CQState (Store Unit) d) (S : Finset (Fin d)) (t : ℕ) : ℝ :=
  (expectedCost (Control.queries m) (probe S t) Δ).toReal

lemma price_eq (Δ : CQState (Store Unit) d) (hΔ : Δ.trace = 1)
    (S : Finset (Fin d)) (hd : 1 < (d : ℕ)) (t : ℕ) :
    price Δ S t = (t : ℝ) + 1 := by
  simp [price, probe_cost S hd, hΔ, ENNReal.toReal_add]

/-- Count-aware descent, with the trial cost read from QProg and continuation
values integrated against the Born distribution. -/
def known (rank : Fin d ≃ Fin d) (Δ : CQState (Store Unit) d) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | t + 1, j + 1 => price Δ (better rank (j + 1)) (lengthFor d (j + 1)) +
      after rank (j + 1) (known rank Δ t)

theorem known_eq (rank : Fin d ≃ Fin d) (Δ : CQState (Store Unit) d) (hΔ : Δ.trace = 1)
    (t : ℕ) : ∀ j < d, known rank Δ t j = MultiSearch.queries rank t j := by
  induction t with
  | zero => intro j _; rfl
  | succ t ih =>
    rintro (_ | j) hj
    · rfl
    rw [known, MultiSearch.queries, price_eq Δ hΔ _ (by omega), calls,
      after_eq rank hj.le (by omega), after_eq rank hj.le (by omega), ih _ hj]
    rw [sum_congr rfl (show ∀ i ∈ range (j + 1), known rank Δ t i =
      MultiSearch.queries rank t i from fun i hi => ih i ((mem_range.mp hi).trans hj))]

theorem rankCost (rank : Fin d ≃ Fin d) (Δ : CQState (Store Unit) d) (hΔ : Δ.trace = 1)
    (t j : ℕ) (hj : j < d) :
    known rank Δ t j = RankCost.truncated (chance (better rank)) (calls d) t j :=
  (known_eq rank Δ hΔ t j hj).trans (recurrence rank t j hj)

theorem known_bound (rank : Fin d ≃ Fin d) (Δ : CQState (Store Unit) d) (hΔ : Δ.trace = 1) :
    let costs := Set.range fun t : ℕ => (∑ j ∈ range d, known rank Δ (t + 1) j) / (d : ℕ)
    BddAbove costs ∧ sSup costs ≤ 40 * (Real.sqrt (d : ℕ) - 1) := by
  have he (t : ℕ) : (∑ j ∈ range d, known rank Δ t j) =
      ∑ j ∈ range d, MultiSearch.queries rank t j :=
    sum_congr rfl fun j hj => known_eq rank Δ hΔ t j (mem_range.mp hj)
  simp_rw [he]
  exact circuitCost rank

/-- Mean cost of one randomized attempt, including the classical comparison. -/
def mixedPrice (Δ : CQState (Store Unit) d) (S : Finset (Fin d)) (M : ℕ) :=
  (price Δ S 0 + (∑ t ∈ range M, price Δ S t) / M) / 2

/-- Expected charges until the first improvement or the end of a block.
A later attempt is paid for only if every preceding attempt failed. -/
def blockPrice (Δ : CQState (Store Unit) d) (S : Finset (Fin d)) (M : ℕ) :=
  firstGain (mix S M) (mixedPrice Δ S M) 8

lemma block_le (Δ : CQState (Store Unit) d) (hΔ : Δ.trace = 1)
    (S : Finset (Fin d)) (hd : 1 < (d : ℕ)) (M : ℕ) (hm : 0 < M) :
    blockPrice Δ S M ≤ 8 * trialMean M := by
  have he : mixedPrice Δ S M = trialMean M := by
    simp [mixedPrice, price_eq Δ hΔ S hd, trialMean]
  have hp := mix_range S M hm
  have hn : 0 ≤ trialMean M := by unfold trialMean; positivity
  have h (l : ℕ) : firstGain (mix S M) (trialMean M) l ≤ l * trialMean M := by
    induction l with
    | zero => simp [firstGain]
    | succ l ih =>
      rw [firstGain, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _) (trialMean M)]
      exact add_le_add le_rfl (le_trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp.2))
        (mul_le_of_le_one_left (by positivity) (sub_le_self _ hp.1)))
  unfold blockPrice
  rw [he]
  simpa using h 8

/-- Finite block horizon for the adaptive first-hit charge. On improvement
the window returns to one. A full failed block doubles it. -/
def adaptive (rank : Fin d ≃ Fin d) (Δ : CQState (Store Unit) d) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | t + 1, M, j + 1 =>
    let S := better rank (j + 1)
    blockPrice Δ S M +
      firstGain (mix S M) (gain rank (j + 1) M (adaptive rank Δ t 1)) 8 +
      miss S M * adaptive rank Δ t (2 * M) (j + 1)

lemma adaptive_le (rank : Fin d ≃ Fin d) (Δ : CQState (Store Unit) d) (hΔ : Δ.trace = 1)
    (t : ℕ) : ∀ M j : ℕ, 0 < M → j < d → adaptive rank Δ t M j ≤ meanQueries rank t M j := by
  induction t with
  | zero => intro M j _ _; exact le_rfl
  | succ t ih =>
    rintro M (_ | k) hm hj
    · exact le_rfl
    let S := better rank (k + 1)
    have h0 : 0 ≤ miss S M := by unfold miss; positivity
    have h1 : miss S M ≤ 1 :=
      pow_le_one₀ (by linarith [(mix_range S M hm).2]) (by linarith [(mix_range S M hm).1])
    rw [adaptive, meanQueries, gain_eq rank hj.le (by omega), gain_eq rank hj.le (by omega),
      firstGain_eq, firstGain_eq]
    refine add_le_add (add_le_add (block_le Δ hΔ S (by omega) M hm) ?_)
      (mul_le_mul_of_nonneg_left (ih _ _ (by omega) hj) h0)
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h1)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun i hi => ih 1 i (by decide) ((mem_range.mp hi).trans hj)

theorem adaptive_bound (rank : Fin d ≃ Fin d) (Δ : CQState (Store Unit) d) (hΔ : Δ.trace = 1) :
    let costs := Set.range fun t : ℕ => (∑ j ∈ range d, adaptive rank Δ t 1 j) / (d : ℕ)
    BddAbove costs ∧ sSup costs ≤ 160 * (Real.sqrt (d : ℕ) - 1) := by
  intro costs
  obtain ⟨hb, hu⟩ := expectedQueries rank
  have h : ∀ x ∈ costs, x ≤ 160 * (Real.sqrt (d : ℕ) - 1) := by
    rintro _ ⟨t, rfl⟩
    refine le_trans ?_ ((le_csSup hb (Set.mem_range_self t)).trans hu)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun j hj => adaptive_le rank Δ hΔ t 1 j (by decide) (mem_range.mp hj)
  exact ⟨⟨_, h⟩, csSup_le (Set.range_nonempty _) h⟩

end MultiSearch.Semantic
end
