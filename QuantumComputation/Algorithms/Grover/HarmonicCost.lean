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
    simp only [born, column]
    change mass S t i = mass S t j
    rw [targetMass S t hi, targetMass S t hj]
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
    sum_congr rfl fun i hi => by rw [ite_eq_left hi]
  have h₂ : (∑ i ∈ Sᶜ, (bornWeight S t i : ℝ≥0∞) * (if i ∈ S then Y i else N)) =
      ∑ i ∈ Sᶜ, (bornWeight S t i : ℝ≥0∞) * N :=
    sum_congr rfl fun i hi => by rw [ite_eq_right (mem_compl.mp hi)]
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
  have h (n : ℕ) : 2 * ∑ t ∈ range n, ((t : ℝ≥0) + 1) =
      (n : ℝ≥0) * (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  simpa only [← Fin.sum_univ_eq_sum_range] using h M

/-- Exact mean number of comparisons in one mixed attempt:
one direct check with probability 1/2, otherwise uniform length below M. -/
theorem meanNN_eq (M : ℕ) (hm : 0 < M) :
    meanNN M = ((M : ℝ≥0) + 3)/4 := by
  unfold meanNN
  rw [← Finset.mul_sum]
  have h : ∑ t : Fin M, ((t.val : ℝ≥0) + 1) = (M : ℝ≥0)*(M+1)/2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ≥0) ≠ 0)).2
    rw [mul_comm]
    exact twice_sum_times M
  rw [h]
  field_simp; ring

private theorem meanNN_coe (M : ℕ) (hm : 0 < M) :
    (meanNN M : ℝ≥0∞) = ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) +
      ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) *
        ∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1) := by
  simp only [meanNN, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum,
    ENNReal.coe_natCast, ENNReal.coe_one,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by positivity : (M : ℝ≥0) ≠ 0)]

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
        rw [show (∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1 + C)) =
          ∑ t : Fin M, (((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1) +
            ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * C) from Finset.sum_congr rfl fun _ _ => mul_add _ _ _,
          Finset.sum_add_distrib, ← Finset.sum_mul, uniformWeight_sum M hm, one_mul]
  unfold attemptLedger
  rw [meanNN_coe M hm]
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

/-- Harmonic potential of a rank j with exactly j better items. -/
def harmonic : ℕ → ℝ≥0
  | 0 => 0
  | j + 1 => harmonic j + ((j + 1 : ℕ) : ℝ≥0)⁻¹

/-- The identity underlying one expected unit of improvement:
one plus the average potential below j is the potential at j. -/
theorem harmonic_sum (j : ℕ) :
    (∑ i ∈ range j, harmonic i) + j = j * harmonic j := by
  induction j with
  | zero => simp [harmonic]
  | succ j ih =>
    rw [sum_range_succ, harmonic, Nat.cast_succ]
    have h : ((j : ℝ≥0) + 1) * ((j : ℝ≥0) + 1)⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    calc
      _ = ((∑ i ∈ range j, harmonic i) + j) + harmonic j + 1 := by ring
      _ = _ := by rw [ih, mul_add, h]; ring

theorem harmonic_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro j
  rw [harmonic]
  exact le_add_of_nonneg_right (by positivity)

theorem harmonic_tail_le (n k : ℕ) :
    harmonic (n+k) ≤ harmonic n + (k : ℝ≥0) * ((n : ℝ≥0) + 1)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, harmonic]
    push_cast
    rw [add_mul, one_mul, ← add_assoc]
    apply add_le_add ih
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    gcongr
    exact_mod_cast (show n ≤ n+k by omega)

theorem harmonic_double (n : ℕ) : harmonic (n+n) ≤ harmonic n + 1 := by
  apply (harmonic_tail_le n n).trans
  gcongr
  calc
    _ ≤ ((n : ℝ≥0)+1) * ((n : ℝ≥0)+1)⁻¹ := by gcongr; simp
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-- A dyadic elementary harmonic bound, avoiding asymptotic analysis. -/
theorem harmonic_pow (L : ℕ) : harmonic (2^L) ≤ (L : ℝ≥0)+1 := by
  induction L with
  | zero => simp [harmonic]
  | succ L ih =>
    rw [pow_succ, Nat.mul_two, Nat.cast_succ]
    apply (harmonic_double _).trans
    gcongr

/-- Remaining reserve, remaining doubling depth, and rank potential.
The term with coefficient six pays the overhead of each started block. -/
def tariff (r k L j : ℕ) : ℝ≥0 :=
  (r : ℝ≥0)/4 + 6*k + 6*L*harmonic j + 1

theorem tariff_mono_k (r k L j : ℕ) : tariff r 0 L j ≤ tariff r k L j := by
  unfold tariff
  gcongr
  positivity

/-- Uniform successful rank selection pays one reset of the doubling
budget L, exactly offset by one expected unit of harmonic potential. -/
theorem marked_tariff_sum (rank : Fin d ≃ Fin d) (j : ℕ) (hj : j ≤ d) (r L : ℕ) :
    ∑ i ∈ better rank j, (tariff r L L (rank i).val : ℝ≥0∞) =
      (j : ℝ≥0∞) * (tariff r 0 L j : ℝ≥0∞) := by
  have he : (∑ i ∈ better rank j, tariff r L L (rank i).val) =
      ∑ i ∈ range j, tariff r L L i := by
    have h := reindex rank hj (fun i => (tariff r L L i : ℝ))
    exact_mod_cast h
  have hh : (∑ i ∈ range j, tariff r L L i) = (j : ℝ≥0)*tariff r 0 L j := by
    calc
      _ = (j : ℝ≥0)*((r : ℝ≥0)/4 + 1) +
          6*L*((∑ i ∈ range j, harmonic i) + j) := by
        simp only [tariff, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
      _ = _ := by rw [harmonic_sum]; simp [tariff]; ring
  exact_mod_cast he.trans hh

/-- Actual finite-horizon reserve bound with a global depth L and a local
depth k. A failed block doubles M so the witness k decreases. A success
resets M to one and the harmonic rank potential pays that reset in expectation. -/
theorem loop_harmonic (rank : Fin d ≃ Fin d) (B L : ℕ) (hB : B < 8 * 2 ^ L) (t : ℕ) :
    ∀ r M k i, 0 < M → r ≤ B → r < 8*M*2^k →
      loopLedger rank t r M i ≤ (tariff r k L (rank i).val : ℝ≥0∞) := by
  induction t with
  | zero =>
    intro r M k i hm hr hk
    rw [loopLedger]
    have h : (1 : ℝ≥0) ≤ tariff r k L (rank i).val := by
      unfold tariff
      exact le_add_of_nonneg_left (by positivity)
    exact_mod_cast h
  | succ t ih =>
    intro r M k i hm hr hk
    rw [loopLedger]
    split
    next hf =>
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        let r' := r - 8*M
        let j := (rank i).val
        let S := better rank j
        let Y := loopLedger rank t r' 1
        let N := loopLedger rank t r' (2*M) i
        let C : ℝ≥0∞ := tariff r' k L j
        have hr' : r' ≤ B := by dsimp [r']; omega
        have hks : r' < 8*1*2^L := by simp; omega
        have hkf : r' < 8*(2*M)*2^k := by
          have hEq : 8*M*2^(k+1) = 8*(2*M)*2^k := by rw [pow_succ]; ring
          rw [hEq] at hk
          exact (Nat.sub_le r _).trans_lt hk
        have hy (a : Fin d) : Y a ≤ (tariff r' L L (rank a).val : ℝ≥0∞) :=
          ih r' 1 L a (by decide) hr' hks
        have hn : N ≤ C := ih r' (2*M) k i (by omega) hr' hkf
        have hcard : S.card = j := size rank (rank i).isLt.le
        have hY : ∑ a ∈ S, Y a ≤ (S.card : ℝ≥0∞)*C := by
          calc
            _ ≤ ∑ a ∈ S, (tariff r' L L (rank a).val : ℝ≥0∞) :=
              sum_le_sum fun a _ => hy a
            _ = (j : ℝ≥0∞)*(tariff r' 0 L j : ℝ≥0∞) :=
              marked_tariff_sum rank j (rank i).isLt.le r' L
            _ ≤ _ := by
              rw [hcard]
              gcongr
              simpa only [C, ENNReal.coe_le_coe] using tariff_mono_k r' k L j
        change blockLedger S M Y N 8 ≤ (tariff r (k+1) L j : ℝ≥0∞)
        apply (block_average_le S M hm Y N C 8 hY hn).trans
        have hc : (8 : ℝ≥0)*meanNN M + tariff r' k L j = tariff r (k+1) L j := by
          rw [meanNN_eq M hm]
          have hcash : (r' : ℝ≥0) + 8*(M : ℝ≥0) = r := by
            exact_mod_cast Nat.sub_add_cancel hf
          unfold tariff
          rw [← hcash, Nat.cast_succ]
          ring
        change 8 * (meanNN M : ℝ≥0∞) + (tariff r' k L j : ℝ≥0∞) ≤ _
        exact_mod_cast hc.le
    next hf =>
      have h : (1 : ℝ≥0) ≤ tariff r k L (rank i).val := by
        unfold tariff
        exact le_add_of_nonneg_left (by positivity)
      exact_mod_cast h

/-- The harmonic potential is monotone in rank. -/
theorem tariff_mono_j (r k L : ℕ) : Monotone (tariff r k L) := by
  intro i j h
  unfold tariff
  gcongr
  exact harmonic_mono h

/-- Actual comparison bound on the compiled budgeted controller.
An explicit power of two witness L bounds the number of successive
window doublings. No hypothetical early termination is introduced. -/
theorem search_harmonic_budget (rank : Fin d ≃ Fin d) (hd : 1 < d)
    (B L : ℕ) (hB : B < 8 * 2 ^ L) (Δ : CQState (Store Unit) d) :
    expectedCost (Control.queries m) (search rank B).code Δ ≤
      (Δ.trace : ℝ≥0∞) * (tariff B L L (d-1) : ℝ≥0∞) := by
  rw [search_exact rank hd B]
  have h (i : Fin d) : loopLedger rank B B 1 i ≤ (tariff B L L (d-1) : ℝ≥0∞) := by
    apply (loop_harmonic rank B L hB B B 1 L i (by decide) le_rfl (by simpa using hB)).trans
    exact_mod_cast tariff_mono_j B L L (by omega : (rank i).val ≤ d-1)
  gcongr
  calc
    _ ≤ ∑ _i : Fin d, ((d : ℝ≥0)⁻¹ : ℝ≥0∞) * (tariff B L L (d-1) : ℝ≥0∞) :=
      Finset.sum_le_sum fun i _ => by gcongr; exact h i
    _ = _ := by
      rw [← Finset.sum_mul]
      calc
        _ = 1 * (tariff B L L (d-1) : ℝ≥0∞) := by
          congr 1
          simpa [ENNReal.coe_inv (by positivity : ((2 ^ m : ℕ) : ℝ≥0) ≠ 0)] using
            uniformWeight_sum d (by positivity)
        _ = _ := one_mul _

/-- At the published finite-error budget, L=m+6 suffices.
The resulting explicit correction is quadratic in log₂ N. -/
theorem program_harmonic_budget (rank : Fin d ≃ Fin d) (hd : 1 < d)
    (Δ : CQState (Store Unit) d) :
    expectedCost (Control.queries m) (program rank) Δ ≤
      (Δ.trace : ℝ≥0∞) *
        (((limit m : ℝ≥0)/4 + 6*(m+6)*(m+2) + 1 : ℝ≥0) : ℝ≥0∞) := by
  have hp : (1 : ℝ) ≤ (d : ℕ) := by exact_mod_cast (show 1 ≤ (2^m : ℕ) by omega)
  have hs : Real.sqrt (d : ℕ) ≤ (d : ℕ) := by
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    nlinarith
  have hlim : limit m ≤ 480*d := by
    unfold limit
    apply Nat.ceil_le.mpr
    push_cast
    gcongr
    simpa using hs
  have hL : limit m < 8*2^(m+6) := by
    rw [pow_add]
    norm_num
    omega
  apply (search_harmonic_budget rank hd (limit m) (m+6) hL Δ).trans
  gcongr
  have hh : harmonic (d-1) ≤ (m : ℝ≥0)+1 :=
    (harmonic_mono (Nat.sub_le _ _)).trans (harmonic_pow m)
  have h : tariff (limit m) (m+6) (m+6) (d-1) ≤
      (limit m : ℝ≥0)/4 + 6*(m+6)*(m+2) + 1 := by
    unfold tariff
    calc
      _ ≤ (limit m : ℝ≥0)/4 + 6*(m+6) + 6*(m+6)*((m : ℝ≥0)+1) + 1 := by push_cast; gcongr
      _ = _ := by ring
  exact_mod_cast h

/-- Exhausting the unroll horizon still pays the terminal assignment. -/
theorem zero_horizon_cost (rank : Fin d ≃ Fin d) (hd : 1 < d)
    (r M : ℕ) (hm : 0 < M) (i : Fin d) (Δ : CQState (Store Unit) d) :
    expectedCost (Control.queries m) (loop rank 0 r M hm i).code Δ = Δ.trace := by
  rw [loop_exact rank hd 0 r M hm i Δ]
  simp [loopLedger]

/-- The harmonic tariff is exact at the true minimum for one funded
unit-window block. This guards against accidentally deleting paid misses. -/
theorem optimum_harmonic_one_sharp (rank : Fin d ≃ Fin d) (hd : 1 < d)
    (L : ℕ) (Δ : CQState (Store Unit) d) :
    expectedCost (Control.queries m) (loop rank 1 8 1 (by decide) (optimum rank)).code Δ =
      (Δ.trace : ℝ≥0∞) * (tariff 8 1 L 0 : ℝ≥0∞) := by
  rw [optimum_one_block_cost rank hd Δ]
  norm_num [tariff, harmonic]

/-- Every trial fails when the target set is empty, and still pays its
verification assignment and the randomly selected number of phase calls. -/
theorem empty_trial_exact (t : ℕ) (Y : Fin d → ℝ≥0∞) (N : ℝ≥0∞) :
    trialLedger (∅ : Finset (Fin d)) t Y N = (t : ℝ≥0∞) + 1 + N := by
  simp [trialLedger, ← Finset.sum_mul, bornWeight_sum, add_assoc]

theorem empty_attempt_exact (M : ℕ) (hm : 0 < M) (Y : Fin d → ℝ≥0∞) (N : ℝ≥0∞) :
    attemptLedger (∅ : Finset (Fin d)) M Y N = (meanNN M : ℝ≥0∞) + N := by
  have hs : (∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) *
      ((t.val : ℝ≥0∞) + 1 + N)) =
      (∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1)) + N := by
    rw [show (∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1 + N)) =
      ∑ t : Fin M, (((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1) +
        ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * N) from Finset.sum_congr rfl fun _ _ => mul_add _ _ _,
      Finset.sum_add_distrib, ← Finset.sum_mul, uniformWeight_sum M hm, one_mul]
  rw [attemptLedger, meanNN_coe M hm]
  simp only [empty_trial_exact, Nat.cast_zero, zero_add, hs]
  calc
    _ = ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) +
        ((2 : ℝ≥0)⁻¹ : ℝ≥0∞) *
          (∑ t : Fin M, ((M : ℝ≥0)⁻¹ : ℝ≥0∞) * ((t.val : ℝ≥0∞) + 1)) +
        (((2 : ℝ≥0)⁻¹ : ℝ≥0∞) + ((2 : ℝ≥0)⁻¹ : ℝ≥0∞)) * N := by ring
    _ = _ := by rw [half_total, one_mul]

theorem empty_block_exact (M : ℕ) (hm : 0 < M) (Y : Fin d → ℝ≥0∞) (N : ℝ≥0∞)
    (l : ℕ) :
    blockLedger (∅ : Finset (Fin d)) M Y N l =
      (l : ℝ≥0∞) * (meanNN M : ℝ≥0∞) + N := by
  induction l with
  | zero => simp [blockLedger]
  | succ l ih =>
    rw [blockLedger, empty_attempt_exact M hm, ih, Nat.cast_succ]
    ring

/-- Reserve for k complete consecutive doubled windows. -/
def fullReserve (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 8*M + fullReserve (2*M) k

theorem fullReserve_eq (M k : ℕ) : fullReserve M k = 8*M*(2^k-1) := by
  induction k generalizing M with
  | zero => simp [fullReserve]
  | succ k ih =>
    rw [fullReserve, ih, pow_succ]
    calc
      _ = 8*M*(1+2*(2^k-1)) := by ring
      _ = _ := by
        congr 1
        have hp : 0 < (2^k : ℕ) := by positivity
        omega

/-- All k funded blocks are executed at the true minimum.
Their time budgets double, but a failed block never exits early. -/
theorem optimum_full_ledger (rank : Fin d ≃ Fin d) (k : ℕ) :
    ∀ M, 0 < M →
      loopLedger rank k (fullReserve M k) M (optimum rank) =
        (((fullReserve M k : ℝ≥0)/4 + 6*k + 1 : ℝ≥0) : ℝ≥0∞) := by
  induction k with
  | zero =>
    intro M hm
    norm_num [loopLedger, fullReserve]
  | succ k ih =>
    intro M hm
    have hf : 8*M ≤ fullReserve M (k+1) := by simp [fullReserve]
    have hs : fullReserve M (k+1) - 8*M = fullReserve (2*M) k := by
      simp [fullReserve]
    rw [loopLedger, ite_eq_left hf]
    simp only [optimum, Equiv.apply_symm_apply, Fin.val_zero]
    rw [show better rank 0 = ∅ by simp [better], hs, empty_block_exact M hm]
    have hh := ih (2*M) (by omega)
    change 8 * (meanNN M : ℝ≥0∞) +
      loopLedger rank k (fullReserve (2*M) k) (2*M) (optimum rank) = _
    rw [hh]
    have hc : (8 : ℝ≥0)*meanNN M +
        ((fullReserve (2*M) k : ℝ≥0)/4 + 6*k + 1) =
        (fullReserve M (k+1) : ℝ≥0)/4 + 6*(k+1) + 1 := by
      rw [meanNN_eq M hm, fullReserve]
      push_cast
      ring
    exact_mod_cast hc

/-- Parametric sharpness of the reserve coefficient and per-block overhead
for a pointwise incumbent at the true minimum. This is an actual QProg
execution, not a lower bound for the uniformly initialized search. -/
theorem optimum_full_reserve_cost (rank : Fin d ≃ Fin d) (hd : 1 < d)
    (M k : ℕ) (hm : 0 < M) (Δ : CQState (Store Unit) d) :
    expectedCost (Control.queries m)
      (loop rank k (8*M*(2^k-1)) M hm (optimum rank)).code Δ =
       (Δ.trace : ℝ≥0∞) *
         ((((8*M*(2^k-1) : ℕ) : ℝ≥0)/4 + 6*k + 1 : ℝ≥0) : ℝ≥0∞) := by
  rw [← fullReserve_eq M k]
  rw [loop_exact rank hd k (fullReserve M k) M hm (optimum rank) Δ, optimum_full_ledger rank k M hm]

end MultiSearch.HarmonicCost
end
