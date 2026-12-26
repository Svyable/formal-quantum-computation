/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.Algorithms.Grover.ExactCost

/-! # Harmonic reserve accounting for the compiled minimum finder

An executed randomized-length trial uses a mean of (M+3)/4 comparisons
including verification. A block reserves 8M but costs at most 2M+6
before its continuation. The additive six is charged to a harmonic
rank potential plus the remaining number of window doublings.
-/

@[expose] public section

noncomputable section
namespace MultiSearch.HarmonicCost
open MultiSearch.ExactCost MultiSearch.Control ResourceCounting Operator QProg Finset
open scoped NNReal ENNReal
variable {m : ℕ}
local notation "d" => 2 ^ m

/-- Born masses agree on all marked indices for every trial length,
including lengths with zero total marked probability. -/
theorem marked_weight_eq (S : Finset (Fin d)) (t : ℕ) (i j : Fin d)
    (hi : i ∈ S) (hj : j ∈ S) :
    (bornWeight S t i : ℝ≥0∞) = (bornWeight S t j : ℝ≥0∞) := by
  have h : born S t i = born S t j := by
    simp only [born, column, targetMass S t hi, targetMass S t hj]
  exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (Subtype.ext h :
    bornWeight S t i = bornWeight S t j)

/-- An unweighted average bound on the marked continuation values
is enough, because actual Born weights on marked indices coincide. -/
theorem marked_average_le (S : Finset (Fin d)) (t : ℕ)
    (Y : Fin d → ℝ≥0∞) (C : ℝ≥0∞)
    (hY : ∑ i ∈ S, Y i ≤ (S.card : ℝ≥0∞) * C) :
    ∑ i ∈ S, (bornWeight S t i : ℝ≥0∞) * Y i ≤
      ∑ i ∈ S, (bornWeight S t i : ℝ≥0∞) * C := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨j, hj⟩ := h
    have he (f : Fin d → ℝ≥0∞) :
        (∑ i ∈ S, (bornWeight S t i : ℝ≥0∞) * f i) =
          (bornWeight S t j : ℝ≥0∞) * ∑ i ∈ S, f i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [marked_weight_eq S t i j hi hj]
    rw [he Y, he (fun _ => C), Finset.sum_const, nsmul_eq_mul]
    gcongr
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- When the failure continuation is bounded individually and success is
bounded on average, the actual Born-weighted continuation is bounded. -/
theorem outcome_average_le (S : Finset (Fin d)) (t : ℕ)
    (Y : Fin d → ℝ≥0∞) (N C : ℝ≥0∞)
    (hY : ∑ i ∈ S, Y i ≤ (S.card : ℝ≥0∞) * C) (hN : N ≤ C) :
    ∑ i, (bornWeight S t i : ℝ≥0∞) * (if i ∈ S then Y i else N) ≤ C := by
  classical
  rw [← sum_add_sum_compl S]
  have h₁ : (∑ i ∈ S, (bornWeight S t i : ℝ≥0∞) * (if i ∈ S then Y i else N)) =
      ∑ i ∈ S, (bornWeight S t i : ℝ≥0∞) * Y i :=
    sum_congr rfl fun i hi => by rw [if_pos hi]
  have h₂ : (∑ i ∈ Sᶜ, (bornWeight S t i : ℝ≥0∞) * (if i ∈ S then Y i else N)) =
      ∑ i ∈ Sᶜ, (bornWeight S t i : ℝ≥0∞) * N :=
    sum_congr rfl fun i hi => by rw [if_neg (mem_compl.mp hi)]
  rw [h₁, h₂]
  calc
    _ ≤ (∑ i ∈ S, (bornWeight S t i : ℝ≥0∞) * C) +
        (∑ i ∈ Sᶜ, (bornWeight S t i : ℝ≥0∞) * C) := by
      refine add_le_add (marked_average_le S t Y C hY) (sum_le_sum fun i _ => ?_)
      gcongr
    _ = C := by rw [sum_add_sum_compl, ← sum_mul, bornWeight_sum, one_mul]

/-- Full trial cost includes the classical verification on every outcome. -/
theorem trial_average_le (S : Finset (Fin d)) (t : ℕ)
    (Y : Fin d → ℝ≥0∞) (N C : ℝ≥0∞)
    (hY : ∑ i ∈ S, Y i ≤ (S.card : ℝ≥0∞) * C) (hN : N ≤ C) :
    trialLedger S t Y N ≤ (t : ℝ≥0∞) + 1 + C := by
  unfold trialLedger
  simp only [mul_add, mul_one, sum_add_distrib, bornWeight_sum]
  rw [add_assoc]
  gcongr
  exact outcome_average_le S t Y N C hY hN

/-- The actual randomized length and comparison count, before its continuation. -/
def meanNN (M : ℕ) : ℝ≥0 :=
  (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ * ∑ t : Fin M, (M : ℝ≥0)⁻¹ * (t.val + 1)

private theorem twice_sum_times (M : ℕ) :
    2 * ∑ t : Fin M, ((t.val : ℝ≥0) + 1) = (M : ℝ≥0) * (M + 1) := by
  rw [Fin.sum_univ_eq_sum_range]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

/-- Exact mean number of comparisons in one mixed attempt:
one direct check with probability 1/2, otherwise uniform length below M. -/
theorem meanNN_eq (M : ℕ) (hm : 0 < M) :
    meanNN M = ((M : ℝ≥0) + 3)/4 := by
  unfold meanNN
  rw [← Finset.mul_sum]
  have h := twice_sum_times M
  have hM : (M : ℝ≥0) ≠ 0 := by positivity
  field_simp
  linear_combination h

private theorem meanNN_coe (M : ℕ) :
    (meanNN M : ℝ≥0∞) = ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) +
      ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) *
        ∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1) := by
  simp only [meanNN, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum,
    ENNReal.coe_natCast, ENNReal.coe_one]

private theorem half_total :
    ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) + ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) = 1 := by
  have h : (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ = 1 := by norm_num
  have hh := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h
  simpa only [ENNReal.coe_add, ENNReal.coe_one,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)] using hh

/-- Uniform-length randomness preserves the marked-average bound, and adds
only its exact mean query price instead of its worst-case price M. -/
theorem attempt_average_le (S : Finset (Fin d)) (M : ℕ) (hm : 0 < M)
    (Y : Fin d → ℝ≥0∞) (N C : ℝ≥0∞)
    (hY : ∑ i ∈ S, Y i ≤ (S.card : ℝ≥0∞) * C) (hN : N ≤ C) :
    attemptLedger S M Y N ≤ (meanNN M : ℝ≥0∞) + C := by
  have ht (t : ℕ) := trial_average_le S t Y N C hY hN
  have hs : (∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * trialLedger S t.val Y N) ≤
      (∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1)) + C := by
    calc
      _ ≤ ∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1 + C) :=
        Finset.sum_le_sum fun i _ => by gcongr; exact ht i.val
      _ = _ := by
        simp only [mul_add, sum_add_distrib]
        rw [← Finset.sum_mul, uniformWeight_sum M hm, one_mul]
  unfold attemptLedger
  rw [meanNN_coe]
  calc
    _ ≤ ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) * (1+C) +
        ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) *
          ((∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1)) + C) := by
      gcongr
      simpa using ht 0
    _ = ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) +
        ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) *
          (∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1)) +
        (((2 : ℝ≥0)⁻¹ : ℝ≥0∞) + ((2 : ℝ≥0)⁻¹ : ℝ≥0∞)) * C := by ring
    _ = _ := by rw [half_total, one_mul]

/-- At most eight attempts are reached. Early stopping on success is
allowed, and failure reuses the remaining block continuation. -/
theorem block_average_le (S : Finset (Fin d)) (M : ℕ) (hm : 0 < M)
    (Y : Fin d → ℝ≥0∞) (N C : ℝ≥0∞) (l : ℕ)
    (hY : ∑ i ∈ S, Y i ≤ (S.card : ℝ≥0∞) * C) (hN : N ≤ C) :
    blockLedger S M Y N l ≤ (l : ℝ≥0∞) * (meanNN M : ℝ≥0∞) + C := by
  induction l with
  | zero => simpa [blockLedger] using hN
  | succ l ih =>
    rw [blockLedger]
    have hY' : ∑ i ∈ S, Y i ≤ (S.card : ℝ≥0∞) *
        ((l : ℝ≥0∞) * (meanNN M : ℝ≥0∞) + C) := by
      apply hY.trans
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    apply (attempt_average_le S M hm Y _ _ hY' ih).trans
    push_cast
    ring_nf
    exact le_rfl

end MultiSearch.HarmonicCost
end
