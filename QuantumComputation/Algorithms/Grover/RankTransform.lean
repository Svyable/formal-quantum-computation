module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weighted rank descent with tied objective values

Group items by distinct objective value, best first. A starting item is sampled
proportionally to weight, then each improvement samples from the strictly better
prefix with the same weights. Mark visiting level j by a factor z j. The product
formula determines every mixed visit statistic. It assumes the sampling law,
independently of how a search subroutine implements it.
-/

@[expose] public noncomputable section

namespace RankCost

open Finset

/-- Weighted average over levels zero through n inclusive. -/
def prefixMean (w F : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range (n + 1), w j * F j) / ∑ j ∈ range (n + 1), w j

/-- Probability mass of the last level within its prefix. -/
def share (w : ℕ → ℝ) (j : ℕ) : ℝ := w j / ∑ i ∈ range (j + 1), w i

/-- The marked path transform factors as for independent Bernoulli visits.
Only prefix masses need to be nonzero for the algebraic identity. -/
theorem markedDescent (w F z : ℕ → ℝ)
    (hw : ∀ n, (∑ i ∈ range (n + 1), w i) ≠ 0) (stop : F 0 = 1)
    (n : ℕ) (step : ∀ j < n, F (j + 1) = z (j + 1) * prefixMean w F j) :
    prefixMean w F n =
      ∏ i ∈ range n, (1 + share w (i + 1) * (z (i + 1) - 1)) := by
  induction n with
  | zero =>
    have h : w 0 ≠ 0 := by simpa using hw 0
    simp [prefixMean, stop, h]
  | succ n ih =>
    rw [prod_range_succ, ← ih (fun j hj ↦ step j (by omega))]
    unfold share
    have h := hw (n + 1)
    rw [sum_range_succ] at h
    rw [prefixMean, sum_range_succ, sum_range_succ w, step n (Nat.lt_succ_self n)]
    unfold prefixMean
    have h' := hw n
    field_simp
    ring

/-- Probability of avoiding every flagged positive level. Flags can depend
on the level, e.g. a set of ranks with expensive oracle calls. -/
theorem avoidLevels (w F : ℕ → ℝ) (flag : ℕ → Bool)
    (hw : ∀ n, (∑ i ∈ range (n + 1), w i) ≠ 0) (stop : F 0 = 1)
    (step : ∀ n, F (n + 1) = if flag (n + 1) then 0 else prefixMean w F n) (n : ℕ) :
    prefixMean w F n =
      ∏ i ∈ range n, (if flag (i + 1) then 1 - share w (i + 1) else 1) := by
  rw [markedDescent w F (fun j ↦ if flag j then 0 else 1) hw stop n
    (fun k _ ↦ by rw [step]; split <;> simp)]
  apply prod_congr rfl
  intro i _
  split <;> ring

/-- For a uniform initial item among n + 1 distinct ranks, evaluating
the improvement-count generating function at two gives exactly n + 2 over two. -/
theorem doubledCount (F : ℕ → ℝ) (stop : F 0 = 1)
    (step : ∀ n : ℕ, F (n + 1) = 2 * ((∑ i ∈ range (n + 1), F i) / (n + 1 : ℝ)))
    (n : ℕ) : (∑ i ∈ range (n + 1), F i) / (n + 1 : ℝ) = (n + 2 : ℝ) / 2 := by
  induction n with
  | zero => simp [stop]
  | succ n ih =>
    rw [sum_range_succ F, step, ih]
    push_cast
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    have h' : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [div_eq_iff h] at ih
    rw [ih]
    field_simp
    ring

/-- T j k is the chance of at least k strict improvements from rank j.
This bounds improvements, excluding unsuccessful search attempts. -/
theorem improvementTail (T : ℕ → ℕ → ℝ) (base : ∀ j, T j 0 = 1)
    (stop : ∀ k, T 0 (k + 1) = 0)
    (step : ∀ j k : ℕ, T (j + 1) (k + 1) =
      (∑ i ∈ range (j + 1), T i k) / (j + 1 : ℝ)) (n k : ℕ) :
    2 ^ k * ((∑ i ∈ range (n + 1), T i k) / (n + 1 : ℝ)) ≤ (n + 2 : ℝ) / 2 := by
  induction k generalizing n with
  | zero =>
    simp only [base, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one, div_self (show (n : ℝ) + 1 ≠ 0 by positivity), pow_zero]
    rw [le_div_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left (by positivity)
  | succ k ih =>
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_sum]
    calc
      _ ≤ ∑ i ∈ range (n + 1), (if i = 0 then (0 : ℝ) else i + 1) := by
        apply sum_le_sum
        intro i _
        cases i with
        | zero => simp [stop]
        | succ i =>
          rw [step, pow_succ', mul_assoc, ite_eq_right (Nat.succ_ne_zero _)]
          apply (mul_le_mul_of_nonneg_left (ih i) (by positivity : (0 : ℝ) ≤ 2)).trans
          push_cast
          exact le_of_eq (by ring)
      _ = (n + 2 : ℝ) / 2 * (n + 1 : ℝ) - 1 := by
        clear ih
        induction n with
        | zero => simp
        | succ n hn =>
          rw [sum_range_succ, hn, ite_eq_right (Nat.succ_ne_zero _)]
          push_cast
          ring
      _ ≤ _ := sub_le_self _ zero_le_one

/-- Distinct ranks in a finite prefix. No recurrence is required above n. -/
theorem uniformMarked (F z : ℕ → ℝ) (stop : F 0 = 1) (n : ℕ)
    (step : ∀ j < n, F (j + 1) = z (j + 1) *
      ((∑ i ∈ range (j + 1), F i) / (j + 1 : ℝ))) :
    (∑ i ∈ range (n + 1), F i) / (n + 1 : ℝ) =
      ∏ i ∈ range n, (1 + 1 / ((i : ℝ) + 1 + 1) * (z (i + 1) - 1)) := by
  have hw : ∀ j : ℕ, (∑ _i ∈ range (j + 1), (1 : ℝ)) ≠ 0 := by
    intro j
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    positivity
  simpa [prefixMean, share] using
    markedDescent (fun _ ↦ 1) F z hw stop n (fun j hj ↦ by
      simpa [prefixMean] using step j hj)

end RankCost
