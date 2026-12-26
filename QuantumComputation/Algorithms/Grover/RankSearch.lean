module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exact and unbounded-horizon costs of uniform rank descent

Rank n means n strictly better items, with a fixed tie-breaking order.
At positive rank n, pay c n and continue uniformly at a rank below n.
For the exact identities E is the expected remaining cost under uniform
selection. The final result bounds all finite horizons and their supremum from
per-attempt data alone. Failures leave the rank unchanged. A quantum circuit
must separately justify this transition law and the attempt budget.
-/

namespace RankCost

open Finset

/-- The cost summed over all possible starting ranks. -/
theorem totalCost (E c : ℕ → ℝ) (stop : E 0 = 0)
    (step : ∀ n : ℕ, E (n + 1) = c (n + 1) + (∑ i ∈ range (n + 1), E i) / (n + 1 : ℝ))
    (k : ℕ) : (∑ i ∈ range (k + 1), E i) =
      (k + 1 : ℝ) * ∑ i ∈ range k, c (i + 1) / (i + 2 : ℝ) := by
  induction k with
  | zero => simp [stop]
  | succ k ih =>
    rw [sum_range_succ E, step k, ih, sum_range_succ]
    push_cast
    have hp : (k : ℝ) + 1 ≠ 0 := by positivity
    have hq : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

/-- A lower rank j contributes c j / (j + 1) to the expected future cost.
The initial rank is charged in full. No monotonicity of costs is required. -/
theorem uniformDescent (E c : ℕ → ℝ) (stop : E 0 = 0)
    (step : ∀ n : ℕ, E (n + 1) = c (n + 1) + (∑ i ∈ range (n + 1), E i) / (n + 1 : ℝ))
    (n : ℕ) :
    E (n + 1) = c (n + 1) + ∑ i ∈ range n, c (i + 1) / (i + 2 : ℝ) := by
  rw [step n, totalCost E c stop step n, mul_div_cancel_left₀ _ (by positivity)]

/-- For a uniform initial rank in 0 through n, each positive rank j is
charged with weight exactly 1 / (j + 1). -/
theorem uniformStart (E c : ℕ → ℝ) (stop : E 0 = 0)
    (step : ∀ n : ℕ, E (n + 1) = c (n + 1) + (∑ i ∈ range (n + 1), E i) / (n + 1 : ℝ))
    (n : ℕ) :
    (∑ i ∈ range (n + 1), E i) / (n + 1 : ℝ) =
      ∑ i ∈ range n, c (i + 1) / (i + 2 : ℝ) := by
  rw [totalCost E c stop step n, mul_div_cancel_left₀ _ (by positivity)]


/-- The elementary inequality behind the potential estimate. -/
private theorem rootStep (x : ℝ) (hx : 0 < x) :
    2 * (Real.sqrt (x + 1) - Real.sqrt x) ≤ 1 / Real.sqrt x := by
  rw [le_div_iff₀ (by positivity : 0 < Real.sqrt x)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x),
    Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity : 0 ≤ x + 1)]

/-- Mean cost at a uniform initial rank among 0,...,n. Only an upper
recurrence up to n is needed. Rank zero incurs no further search cost. -/
theorem meanCostBound (E : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (n : ℕ)
    (stop : E 0 ≤ 0)
    (step : ∀ k < n, E (k + 1) ≤ B / Real.sqrt (k + 1 : ℝ) +
      (∑ i ∈ range (k + 1), E i) / (k + 1 : ℝ)) :
    (∑ i ∈ range (n + 1), E i) / (n + 1 : ℝ) ≤
      2 * B - 2 * B / Real.sqrt (n + 1 : ℝ) := by
  induction n with
  | zero => simpa using stop
  | succ n ih =>
    have prev := ih fun k hk => step k (Nat.lt_succ_of_lt hk)
    have last := step n (Nat.lt_succ_self n)
    have hroot := rootStep (n + 1 : ℝ) (by positivity)
    rw [sum_range_succ E]
    push_cast
    generalize (∑ i ∈ range (n + 1), E i) = s at *
    have hx : 0 < (n : ℝ) + 1 := by positivity
    generalize (n : ℝ) + 1 = x at *
    have hv : E (n + 1) ≤ 2 * B - B / Real.sqrt x := by
      linarith [show 2 * B / Real.sqrt x = 2 * (B / Real.sqrt x) by ring]
    rw [div_le_iff₀ hx] at prev
    rw [div_le_iff₀ (by positivity : 0 < x + 1)]
    have hs (y : ℝ) (hy : 0 < y) :
        (2 * B - 2 * B / Real.sqrt y) * y = 2 * B * (y - Real.sqrt y) := by
      rw [sub_mul, div_mul_eq_mul_div, div_eq_iff (by positivity : Real.sqrt y ≠ 0) |>.mpr
        (show 2 * B * y = 2 * B * Real.sqrt y * Real.sqrt y by
          rw [mul_assoc (2 * B), Real.mul_self_sqrt hy.le])]
      ring
    rw [hs x hx] at prev
    rw [hs (x + 1) (by positivity)]
    have inc := mul_le_mul_of_nonneg_left hroot hB
    rw [← mul_div_assoc, mul_one] at inc
    linarith

/-- Failed attempts stay at the same rank. On success the expected continuation
is at most the uniform average over strictly better ranks. All costs are finite.
The per-attempt budget is scaled by the success probability, which may depend on rank. -/
structure RetryBound (E p cost : ℕ → ℝ) (B : ℝ) (n : ℕ) : Prop where
  stop : E 0 ≤ 0
  prob : ∀ k < n, 0 < p (k + 1) ∧ p (k + 1) ≤ 1
  budget : ∀ k < n, cost (k + 1) ≤ p (k + 1) * (B / Real.sqrt (k + 1 : ℝ))
  attempt : ∀ k < n, E (k + 1) ≤ cost (k + 1) + (1 - p (k + 1)) * E (k + 1) +
    p (k + 1) * ((∑ i ∈ range (k + 1), E i) / (k + 1 : ℝ))

variable {E p cost : ℕ → ℝ} {B : ℝ} {n : ℕ}

/-- Eliminate the self-loop without a uniform lower bound on success probability. -/
theorem RetryBound.step (h : RetryBound E p cost B n) (k : ℕ) (hk : k < n) :
    E (k + 1) ≤ B / Real.sqrt (k + 1 : ℝ) +
      (∑ i ∈ range (k + 1), E i) / (k + 1 : ℝ) := by
  apply le_of_mul_le_mul_left _ (h.prob k hk).1
  linarith [h.attempt k hk, h.budget k hk]

/-- For N = n+1 items, a budget A√N/√j per successful improvement from rank j
gives the finite bound 2A(√N - 1) for a uniform initial rank. -/
theorem uniformSearch {A : ℝ} (ha : 0 ≤ A)
    (h : RetryBound E p cost (A * Real.sqrt (n + 1 : ℝ)) n) :
    (∑ i ∈ range (n + 1), E i) / (n + 1 : ℝ) ≤
      2 * A * (Real.sqrt (n + 1 : ℝ) - 1) := by
  refine (meanCostBound E _ (by positivity) n h.stop h.step).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  ring

/-- An arbitrary positive initial rank also gives a square-root cost bound. -/
theorem RetryBound.fixedStart (h : RetryBound E p cost B n) (hb : 0 ≤ B)
    (k : ℕ) (hk : k < n) :
    E (k + 1) ≤ 2 * B - B / Real.sqrt (k + 1 : ℝ) := by
  have hm := meanCostBound E B hb k h.stop fun i hi => h.step i (hi.trans hk)
  linarith [h.step k hk, show 2 * B / Real.sqrt (k + 1 : ℝ) =
    2 * (B / Real.sqrt (k + 1 : ℝ)) by ring]

/-- Expected cost charged during at most t attempts from rank j. The two zero
cases correspond to exhausting the horizon and reaching the optimum. -/
noncomputable def truncated (p cost : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | t + 1, k + 1 => cost (k + 1) + (1 - p (k + 1)) * truncated p cost t (k + 1) +
      p (k + 1) * ((∑ i ∈ range (k + 1), truncated p cost t i) / (k + 1 : ℝ))

/-- The model assumptions only refer to individual attempts. -/
structure AttemptBudget (p cost : ℕ → ℝ) (B : ℝ) (n : ℕ) : Prop where
  nonneg : ∀ k < n, 0 ≤ cost (k + 1)
  prob : ∀ k < n, 0 < p (k + 1) ∧ p (k + 1) ≤ 1
  budget : ∀ k < n, cost (k + 1) ≤ p (k + 1) * (B / Real.sqrt (k + 1 : ℝ))

private theorem AttemptBudget.next_le (h : AttemptBudget p cost B n)
    (t k : ℕ) (hk : k < n)
    (ih : ∀ j ≤ n, truncated p cost t j ≤ truncated p cost (t + 1) j) :
    truncated p cost (t + 1) (k + 1) ≤ truncated p cost (t + 2) (k + 1) := by
  conv_lhs => rw [truncated]
  conv_rhs => rw [truncated]
  have hp := h.prob k hk
  exact add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _ hk) (sub_nonneg.mpr hp.2)))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sum_le_sum fun j hj => ih j ((mem_range.mp hj).le.trans hk)) (by positivity)) hp.1.le)

/-- More attempts cannot decrease the accumulated charge. -/
theorem AttemptBudget.mono (h : AttemptBudget p cost B n) (t : ℕ) :
    ∀ j ≤ n, truncated p cost t j ≤ truncated p cost (t + 1) j := by
  induction t with
  | zero =>
    rintro (_ | k) hk
    · simp [truncated]
    · simpa [truncated] using h.nonneg k hk
  | succ t ih =>
    rintro (_ | k) hk
    · simp [truncated]
    · exact h.next_le t k hk ih

/-- Each positive horizon satisfies the upper recurrence by monotonicity. -/
theorem AttemptBudget.retry (h : AttemptBudget p cost B n) (t : ℕ) :
    RetryBound (truncated p cost (t + 1)) p cost B n where
  stop := by simp [truncated]
  prob := h.prob
  budget := h.budget
  attempt k hk := by
    have hh := h.next_le t k hk (h.mono t)
    conv_rhs at hh => rw [truncated]
    exact hh

/-- For nonnegative charges, define unbounded-horizon cost as the supremum
of positive-horizon means. We prove boundedness before taking the supremum. -/
theorem unboundedSearch {A : ℝ} (ha : 0 ≤ A)
    (h : AttemptBudget p cost (A * Real.sqrt (n + 1 : ℝ)) n) :
    let costs := Set.range (fun t : ℕ =>
      (∑ i ∈ range (n + 1), truncated p cost (t + 1) i) / (n + 1 : ℝ))
    BddAbove costs ∧ sSup costs ≤ 2 * A * (Real.sqrt (n + 1 : ℝ) - 1) := by
  intro costs
  have hu : ∀ x ∈ costs, x ≤ 2 * A * (Real.sqrt (n + 1 : ℝ) - 1) := by
    rintro _ ⟨t, rfl⟩
    exact uniformSearch ha (h.retry t)
  exact ⟨⟨_, hu⟩, csSup_le (Set.range_nonempty _) hu⟩
end RankCost
