module

public import QuantumComputation.Algorithms.Grover.MultiTarget

/-!
# Rank - oblivious minimum search

Start at a uniform incumbent. Each block uses eight independent trials. In each,
a fair coin chooses zero iterations or a uniform length below the window M.
Keep the first verified improvement and reset M to one, or double M on failure.
Each trial needs at most M oracle calls including verification.

The implementation uses membership in the better set, never its size. The
potential and scale use that size only in the analysis. We bound the mean
query charge until first reaching the minimum, without a certificate of arrival.
-/

@[expose] public section

noncomputable section
namespace MultiSearch
open Finset

/-- Quadratic potential whose increments telescope the marked probabilities. -/
def flux (q a b : ℝ) := (a - b) * (q * a + (1 - q) * b)

lemma energy (q : ℝ) (t : ℕ) :
    q * (amps q t).1 ^ 2 + (1 - q) * (amps q t).2 ^ 2 = 1 := by
  induction t with
  | zero => simp [amps]
  | succ t ih =>
    rw [amps]; apply Eq.trans _ ih
    ring

lemma telescoping (q : ℝ) (M : ℕ) :
    4 * (∑ t ∈ range M, q * (amps q t).1 ^ 2) =
      2 * M - flux q (amps q M).1 (amps q M).2 := by
  induction M with
  | zero => simp [amps, flux]
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih, amps]
    push_cast
    unfold flux
    linear_combination 2 * (energy q M)

lemma flux_le {q r : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1 / 2) (hr : 1 ≤ r)
    (he : q * r ^ 2 = 1) (t : ℕ) :
    flux q (amps q t).1 (amps q t).2 ≤ r := by
  let a := (amps q t).1
  let b := (amps q t).2
  let u := q * a + (1 - q) * b
  have en : q * (1 - q) * (a - b) ^ 2 + u ^ 2 = 1 := by
    unfold u a b
    linear_combination energy q t
  have hf : q * (1 - q) * (flux q a b) ^ 2 ≤ 1 / 4 := by
    change q * (1 - q) * ((a - b) * u) ^ 2 ≤ _
    nlinarith [sq_nonneg (u ^ 2 - 1 / 2),
      congrArg (fun x : ℝ => x * u ^ 2) en]
  have hp : 0 < q := lt_of_le_of_ne hq (by intro h; rw [← h] at he; norm_num at he)
  have hh : (flux q a b) ^ 2 ≤ r ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < q * (1 - q) by nlinarith)
    nlinarith [show q * (1 - q) * r ^ 2 = 1 - q by rw [mul_right_comm, he, one_mul]]
  change flux q a b ≤ r
  nlinarith

variable {D : ℕ} [NeZero D]

/-- Success probability of the fair mixture of zero and random iteration counts. -/
def mix (S : Finset (Fin D)) (M : ℕ) :=
  (success S 0 + (∑ t ∈ range M, success S t) / M) / 2

lemma mixed_lower (S : Finset (Fin D)) {r : ℝ} (hr : 1 ≤ r)
    (he : S.card / (D : ℝ) * r ^ 2 = 1) (M : ℕ) (hM : r ≤ M) : 1 / 8 ≤ mix S M := by
  let q := S.card / (D : ℝ)
  have hq : 0 ≤ q := by unfold q; positivity
  have hm : (0 : ℝ) < M := by linarith
  unfold mix
  simp_rw [total]
  change 1 / 8 ≤ (q * (amps q 0).1 ^ 2 + (∑ t ∈ range M, q * (amps q t).1 ^ 2) / M) / 2
  rw [show q * (amps q 0).1 ^ 2 = q by simp [amps]]
  by_cases hs : q ≤ 1 / 2
  · have hh : (1 : ℝ) / 4 ≤ (∑ t ∈ range M, q * (amps q t).1 ^ 2) / M := by
      rw [le_div_iff₀ hm]
      linarith [telescoping q M, flux_le hq hs hr he M]
    linarith
  · have h : 0 ≤ (∑ t ∈ range M, q * (amps q t).1 ^ 2) / M := by positivity
    linarith

variable {m : ℕ}
local notation "d" => 2 ^ m

lemma success_range (S : Finset (Fin d)) (t : ℕ) : 0 ≤ success S t ∧ success S t ≤ 1 := by
  have h : ∑ i, mass S t i = 1 := by simpa only [born, column, mass] using normalized S t
  refine ⟨sum_nonneg fun _ _ => Complex.normSq_nonneg _, ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    Complex.normSq_nonneg _).trans h.le

lemma mix_range (S : Finset (Fin d)) (M : ℕ) (h : 0 < M) :
    0 ≤ mix S M ∧ mix S M ≤ 1 := by
  have hsum : (∑ t ∈ range M, success S t) ≤ ∑ _t ∈ range M, (1 : ℝ) :=
    sum_le_sum fun i _ => (success_range S i).2
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
  have h1 := (div_le_one (by positivity : (0 : ℝ) < M)).mpr hsum
  have h0 := div_nonneg (sum_nonneg (s := range M) fun i _ => (success_range S i).1)
    (Nat.cast_nonneg (α := ℝ) M)
  unfold mix
  constructor <;> linarith [(success_range S 0).1, (success_range S 0).2]

/-- Eight fresh trials in a block, retaining the first verified improvement. -/
def miss (S : Finset (Fin D)) (M : ℕ) := (1 - mix S M) ^ 8

/-- Budget for one improvement from window M at inverse amplitude r. -/
def potential (r : ℝ) (M : ℕ) : ℝ :=
  if r ≤ M then 32 * M else 80 * r - 8 * M

lemma pay (S : Finset (Fin d)) {r : ℝ} (hr : 1 ≤ r)
    (he : S.card / ((d : ℕ) : ℝ) * r ^ 2 = 1) (M : ℕ) (h : 0 < M) :
    8 * (M : ℝ) + miss S M * potential r (2 * M) ≤ potential r M := by
  have hb := mix_range S M h
  have hp : 0 ≤ 1 - mix S M := by linarith [hb.2]
  have hm : 0 ≤ (M : ℝ) := by positivity
  unfold miss potential
  push_cast
  split_ifs with h2 h1 h1
  · have hq := mixed_lower S hr he M h1
    have hl := pow_le_pow_left₀ hp (show 1 - mix S M ≤ 7 / 8 by linarith) 8
    nlinarith [mul_le_mul_of_nonneg_right hl hm]
  · have hl := pow_le_pow_left₀ hp (show 1 - mix S M ≤ 1 by linarith [hb.1]) 8
    nlinarith [mul_le_mul_of_nonneg_right hl hm]
  · linarith
  · have hl := pow_le_pow_left₀ hp (show 1 - mix S M ≤ 1 by linarith [hb.1]) 8
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ 80 * r - 8 * (2 * M) by linarith)]

/-- An independent fair coin chooses either zero iterations or a uniform length below M.
Only marked outcomes earn a continuation value. -/
def gain (rank : Fin d ≃ Fin d) (j M : ℕ) (f : ℕ → ℝ) :=
  let S := better rank j
  let g := fun t => ∑ i ∈ S, born S t i * f (rank i).val
  (g 0 + (∑ t ∈ range M, g t) / M) / 2

lemma gain_eq (rank : Fin d ≃ Fin d) {j : ℕ} (hj : j ≤ d) (hp : 0 < j)
    (M : ℕ) (f : ℕ → ℝ) :
    gain rank j M f = mix (better rank j) M * ((∑ i ∈ range j, f i) / j) := by
  let S := better rank j
  have hc : S.card = j := size rank hj
  have ht (t : ℕ) : (∑ i ∈ S, born S t i * f (rank i).val) =
      success S t * ((∑ i ∈ range j, f i) / j) := by
    rw [← reindex rank hj f, ← mul_div_assoc, mul_div_right_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [born, column]
    change mass S t i * _ = _
    rw [targetMass S t hi, total, hc]
    have hj' : (j : ℝ) ≠ 0 := by positivity
    field_simp
  unfold gain
  dsimp only
  unfold S at ht
  simp_rw [ht]
  rw [← sum_mul]
  unfold mix
  ring

/-- Expected contribution from the first successful trial in a block. -/
def firstGain (p g : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => g + (1 - p) * firstGain p g l

lemma firstGain_eq (p v : ℝ) (l : ℕ) :
    firstGain p (p * v) l = (1 - (1 - p) ^ l) * v := by
  induction l with
  | zero => simp [firstGain]
  | succ l ih => rw [firstGain, ih, pow_succ]; ring

/-- For every payoff, conditioning on a verified improvement gives exactly
the uniform law on all better ranks, even after retaining the first hit. -/
theorem blockUniform (rank : Fin d ≃ Fin d) {j : ℕ} (hj : j ≤ d) (hp : 0 < j)
    (M : ℕ) (f : ℕ → ℝ) (hit : 0 < 1 - miss (better rank j) M) :
    firstGain (mix (better rank j) M) (gain rank j M f) 8 / (1 - miss (better rank j) M) =
      (∑ i ∈ range j, f i) / j := by
  rw [gain_eq rank hj hp, firstGain_eq]
  exact mul_div_cancel_left₀ _ hit.ne'

/-- Fresh attempts after failure double the window. Improvement resets it to one.
Charge the worst-case block length including one verification query per trial. -/
def charge (rank : Fin d ≃ Fin d) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | t + 1, M, j + 1 =>
    let S := better rank (j + 1)
    8 * M + firstGain (mix S M) (gain rank (j + 1) M (charge rank t 1)) 8 +
      miss S M * charge rank t (2 * M) (j + 1)

/-- Inverse square root of the marked fraction for positive rank j. -/
def scale (D j : ℕ) := Real.sqrt D / Real.sqrt j

/-- Per-improvement query budget used to compare with uniform rank descent. -/
def allowance (D j : ℕ) := 80 * scale D j

/-- Truncated cost of always improving at the comparison budget. -/
def cap (D t j : ℕ) := RankCost.truncated (fun _ => 1) (allowance D) t j

lemma cap_step (D t k : ℕ) :
    cap D (t + 1) (k + 1) = allowance D (k + 1) +
      (∑ i ∈ range (k + 1), cap D t i) / ((k : ℝ) + 1) := by
  simp [cap, RankCost.truncated]

lemma cap_mono (D t j : ℕ) : cap D t j ≤ cap D (t + 1) j := by
  have h : RankCost.AttemptBudget (fun _ => 1) (allowance D) (80 * Real.sqrt D) j := by
    constructor
    · intros; unfold allowance scale; positivity
    · intros; norm_num
    · intros; unfold allowance scale; push_cast; rw [one_mul, mul_div_assoc]
  exact h.mono t j le_rfl

lemma init_le {r : ℝ} (hr : 1 ≤ r) : potential r 1 ≤ 80 * r := by
  unfold potential
  split <;> norm_num; linarith

lemma scale_ge {j : ℕ} (hj : j < d) (hp : 0 < j) : 1 ≤ scale d j := by
  unfold scale
  exact (one_le_div (by positivity)).mpr (Real.sqrt_le_sqrt (by exact_mod_cast hj.le))

lemma charge_le (rank : Fin d ≃ Fin d) (t : ℕ) :
    ∀ (M j : ℕ), 0 < M → j < d → 0 < j →
    charge rank t M j + allowance d j ≤ cap d (t + 1) j + potential (scale d j) M := by
  induction t with
  | zero =>
    rintro M (_ | k) hM hj hp
    · omega
    have hr := scale_ge hj hp
    rw [cap_step]
    simp only [charge, cap, RankCost.truncated, sum_const_zero, zero_div, add_zero, zero_add]
    unfold potential
    split <;> linarith
  | succ t ih =>
    rintro M (_ | k) hM hj hp
    · omega
    let S := better rank (k + 1)
    let r := scale d (k + 1)
    let v := (∑ i ∈ range (k + 1), cap d (t + 1) i) / ((k : ℝ) + 1)
    have hr : 1 ≤ r := scale_ge hj hp
    have he : S.card / ((d : ℕ) : ℝ) * r ^ 2 = 1 := by
      rw [show S.card = k + 1 from size rank hj.le]
      unfold r scale
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp
    have hm : 0 ≤ miss S M := by unfold miss; positivity
    have hl : miss S M ≤ 1 :=
      pow_le_one₀ (by linarith [(mix_range S M hM).2]) (by linarith [(mix_range S M hM).1])
    have hstay : charge rank t (2 * M) (k + 1) ≤ v + potential r (2 * M) := by
      have hh := ih (2 * M) (k + 1) (by omega) hj hp
      have hh' := cap_mono d (t + 1) (k + 1)
      rw [cap_step d (t + 1)] at hh'
      unfold v r
      linarith
    have himp : (∑ i ∈ range (k + 1), charge rank t 1 i) / ((k + 1 : ℕ) : ℝ) ≤ v := by
      push_cast
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro i hi
      have hi' := (mem_range.mp hi).trans hj
      by_cases hz : i = 0
      · subst i; cases t <;> simp [cap, charge, RankCost.truncated]
      have hh := ih 1 i (by decide) hi' (by omega)
      have hh' := init_le (scale_ge hi' (by omega))
      unfold allowance at hh
      linarith
    rw [charge, cap_step]
    rw [gain_eq rank hj.le hp, firstGain_eq]
    change 8 * (M : ℝ) + (1 - miss S M) * _ + miss S M * _ + allowance d (k + 1) ≤
      allowance d (k + 1) + v + potential r M
    linarith [pay S hr he M hM, mul_le_mul_of_nonneg_left himp (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left hstay hm]

/-- The search uses only the current comparison oracle, a window and fresh randomness.
Rank zero is absorbing for the hitting-cost analysis. -/
theorem blindCost (rank : Fin d ≃ Fin d) :
    let costs := Set.range fun t : ℕ => (∑ j ∈ range d, charge rank t 1 j) / (d : ℕ)
    BddAbove costs ∧ sSup costs ≤ 160 * (Real.sqrt (d : ℕ) - 1) := by
  intro costs
  have hd : (d : ℕ) = (d : ℕ) - 1 + 1 := by have := Nat.one_le_two_pow (n := m); omega
  have h : RankCost.AttemptBudget (fun _ => 1) (allowance d)
      (80 * Real.sqrt (↑((d : ℕ) - 1) + 1)) ((d : ℕ) - 1) := by
    constructor
    · intros; unfold allowance scale; positivity
    · intros; norm_num
    · intros
      have eq : ((d : ℕ) : ℝ) = ↑((d : ℕ) - 1) + 1 := by exact_mod_cast hd
      unfold allowance scale
      rw [eq, one_mul, mul_div_assoc, Nat.cast_add, Nat.cast_one]
  have hu : ∀ x ∈ costs, x ≤ 160 * (Real.sqrt (d : ℕ) - 1) := by
    rintro _ ⟨t, rfl⟩
    have hc : (∑ j ∈ range d, charge rank t 1 j) ≤ ∑ j ∈ range d, cap d (t + 1) j := by
      apply sum_le_sum
      intro j hj
      by_cases hz : j = 0
      · subst j; cases t <;> simp [cap, charge, RankCost.truncated]
      have hh := charge_le rank t 1 j (by decide) (mem_range.mp hj) (by omega)
      have hi := init_le (scale_ge (mem_range.mp hj) (by omega))
      unfold allowance at hh
      linarith
    apply (div_le_div_of_nonneg_right hc (by positivity)).trans
    have hb := RankCost.uniformSearch (by norm_num) (h.retry t)
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← hd, show (2 : ℝ) * 80 = 160 by norm_num] at hb
    simpa only [Nat.cast_one, cap] using hb
  exact ⟨⟨_, hu⟩, csSup_le (Set.range_nonempty _) hu⟩

/-- One call verifies the measured candidate. The fair coin either skips all
iterations or chooses a uniform number of phase queries below M. -/
def trialMean (M : ℕ) : ℝ :=
  (1 + (∑ t ∈ range M, ((t : ℝ) + 1)) / M) / 2

lemma trialMean_le (M : ℕ) (hm : 0 < M) : trialMean M ≤ M := by
  have hu : (∑ t ∈ range M, ((t : ℝ) + 1)) ≤ ∑ _t ∈ range M, (M : ℝ) := by
    refine sum_le_sum fun i hi => ?_
    exact_mod_cast (show i + 1 ≤ M from mem_range.mp hi)
  simp only [sum_const, card_range, nsmul_eq_mul] at hu
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < M)).mpr hu
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hm
  unfold trialMean
  linarith

/-- All eight trials are executed, and the first verified improvement is kept.
This counts actual mean phase and verification queries, without padding. -/
def meanQueries (rank : Fin d ≃ Fin d) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | t + 1, M, j + 1 =>
    let S := better rank (j + 1)
    8 * trialMean M +
      firstGain (mix S M) (gain rank (j + 1) M (meanQueries rank t 1)) 8 +
      miss S M * meanQueries rank t (2 * M) (j + 1)

lemma meanQueries_le (rank : Fin d ≃ Fin d) (t : ℕ) :
    ∀ M j : ℕ, 0 < M → j < d → meanQueries rank t M j ≤ charge rank t M j := by
  induction t with
  | zero => intro M j _ _; exact le_rfl
  | succ t ih =>
    rintro M (_ | k) hm hj
    · exact le_rfl
    let S := better rank (k + 1)
    have h0 : 0 ≤ miss S M := by unfold miss; positivity
    have h1 : miss S M ≤ 1 :=
      pow_le_one₀ (by linarith [(mix_range S M hm).2]) (by linarith [(mix_range S M hm).1])
    rw [meanQueries, charge, gain_eq rank hj.le (by omega), gain_eq rank hj.le (by omega),
      firstGain_eq, firstGain_eq]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (trialMean_le M hm) (by norm_num)) ?_) (mul_le_mul_of_nonneg_left
      (ih _ _ (by omega) hj) h0)
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h1)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun i hi => ih 1 i (by decide) ((mem_range.mp hi).trans hj)

/-- Uniform-start mean hitting cost for the adaptive circuit, as a supremum
over block horizons. No rank count or lower bound on the target density is input. -/
theorem expectedQueries (rank : Fin d ≃ Fin d) :
    let costs := Set.range fun t : ℕ => (∑ j ∈ range d, meanQueries rank t 1 j) / (d : ℕ)
    BddAbove costs ∧ sSup costs ≤ 160 * (Real.sqrt (d : ℕ) - 1) := by
  intro costs
  obtain ⟨hb, hu⟩ := blindCost rank
  have h : ∀ x ∈ costs, x ≤ 160 * (Real.sqrt (d : ℕ) - 1) := by
    rintro _ ⟨t, rfl⟩
    have hc := le_csSup hb (Set.mem_range_self t)
    refine le_trans ?_ (hc.trans hu)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun j hj => meanQueries_le rank t 1 j (by decide) (mem_range.mp hj)
  exact ⟨⟨_, h⟩, csSup_le (Set.range_nonempty _) h⟩

end MultiSearch
end
