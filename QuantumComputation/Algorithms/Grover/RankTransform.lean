module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Multiplicative costs of rank descent

For a uniform start on ranks 0 through n, solve the first-step equations for
the expected product of per-visit weights. Indicator weights give avoidance
probabilities. For a probability generating function at z, a deterministic
charge c contributes weight z ^ c. The equations are hypotheses, so applying
this to a quantum program still requires proving its transition law.
-/

@[expose] public section

namespace RankTransform

open Finset

/-- Each positive rank j contributes the factor (j + w j) / (j + 1). -/
theorem uniformStart (F w : ℕ → ℝ) (stop : F 0 = 1)
    (step : ∀ k : ℕ, F (k + 1) = w (k + 1) *
      ((∑ i ∈ range (k + 1), F i) / (k + 1 : ℝ))) (n : ℕ) :
    (∑ i ∈ range (n + 1), F i) / (n + 1 : ℝ) =
      ∏ k ∈ range n, ((k + 1 : ℝ) + w (k + 1)) / (k + 2 : ℝ) := by
  induction n with
  | zero => simp [stop]
  | succ n ih =>
    rw [prod_range_succ, ← ih, sum_range_succ F (n + 1), step n]
    push_cast
    field_simp
    ring

/-- Separate the transform mass of successful attempts (a) from that of retries
(b). This permits different cost distributions on success and failure.
For an ordinary probability generating function assume retry mass below one. -/
theorem withRetries (F a b : ℕ → ℝ) (stop : F 0 = 1)
    (retry : ∀ k : ℕ, b (k + 1) < 1)
    (step : ∀ k : ℕ, F (k + 1) = a (k + 1) *
      ((∑ i ∈ range (k + 1), F i) / (k + 1 : ℝ)) + b (k + 1) * F (k + 1))
    (n : ℕ) :
    (∑ i ∈ range (n + 1), F i) / (n + 1 : ℝ) =
      ∏ k ∈ range n, ((k + 1 : ℝ) + a (k + 1) / (1 - b (k + 1))) / (k + 2 : ℝ) := by
  apply uniformStart F (fun j ↦ a j / (1 - b j)) stop
  intro k
  rw [div_mul_eq_mul_div, eq_div_iff (sub_pos.mpr (retry k)).ne']
  linarith only [step k]


/-- Exponential envelope for the deadline tail measured in attempts. A failed
attempt leaves the rank unchanged. A success moves uniformly to a lower rank.
The envelope charges rank zero one unit even though its actual tail is zero. -/
noncomputable def envelope (p : ℕ → ℝ) (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => z * p (k + 1) / (1 - z * (1 - p (k + 1))) *
      ((∑ i ∈ range (k + 1), if _h : i < k + 1 then envelope p z i else 0) / (k + 1 : ℝ))
termination_by n => n

private theorem envelope_step (p : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    envelope p z (k + 1) = z * p (k + 1) / (1 - z * (1 - p (k + 1))) *
      ((∑ i ∈ range (k + 1), envelope p z i) / (k + 1 : ℝ)) := by
  rw [envelope]
  congr 2
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi]

variable (p : ℕ → ℝ) (z : ℝ) (hz : 1 ≤ z)
  (hp : ∀ i, p (i + 1) ≤ 1) (hr : ∀ i, z * (1 - p (i + 1)) < 1)

include hz hr in
private theorem one_le_envelope (n : ℕ) : 1 ≤ envelope p z n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [envelope]
    | succ k =>
      rw [envelope_step]
      apply one_le_mul_of_one_le_of_one_le
      · rw [le_div_iff₀ (sub_pos.mpr (hr k))]
        linarith
      · rw [le_div_iff₀ (by positivity)]
        simpa using sum_le_sum (s := range (k + 1)) (f := fun _ ↦ (1 : ℝ))
          (g := envelope p z) (fun i hi ↦ ih i (mem_range.mp hi))

include hz hp hr in
/-- A geometric tail for uniform initial rank. The first argument of T is
the remaining number of attempts, the second is the current rank. Only an
upper recurrence is required, allowing earlier termination. -/
theorem deadline (T : ℕ → ℕ → ℝ) (base : ∀ j, T 0 j ≤ 1)
    (stop : ∀ t, T t 0 ≤ 0)
    (step : ∀ t k : ℕ, T (t + 1) (k + 1) ≤
      p (k + 1) * ((∑ i ∈ range (k + 1), T t i) / (k + 1 : ℝ)) +
      (1 - p (k + 1)) * T t (k + 1)) (n t : ℕ) :
    (∑ i ∈ range (n + 1), T t i) / (n + 1 : ℝ) ≤
      (∏ k ∈ range n, ((k + 1 : ℝ) + z * p (k + 1) /
        (1 - z * (1 - p (k + 1)))) / (k + 2 : ℝ)) / z ^ t := by
  have hz' : 0 < z := by linarith
  have hb (s j : ℕ) : z ^ s * T s j ≤ envelope p z j := by
    induction s generalizing j with
    | zero => simpa using (base j).trans (one_le_envelope p z hz hr j)
    | succ s ih =>
      cases j with
      | zero =>
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (stop _)).trans
          (by rw [envelope]; exact zero_le_one)
      | succ k =>
        have hpos : 0 ≤ p (k + 1) := by
          by_contra! h
          exact (hr k).not_ge (one_le_mul_of_one_le_of_one_le hz (by linarith))
        have hrec := envelope_step p z k
        rw [div_mul_eq_mul_div, eq_div_iff (sub_pos.mpr (hr k)).ne'] at hrec
        refine (mul_le_mul_of_nonneg_left (step s k) (by positivity : 0 ≤ z ^ (s + 1))).trans ?_
        have ha := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sum_le_sum (s := range (k + 1)) (fun i _ ↦ ih i))
            (by positivity : 0 ≤ (k + 1 : ℝ))) (mul_nonneg hz'.le hpos)
        rw [← mul_sum, mul_div_assoc] at ha
        have hc := mul_le_mul_of_nonneg_left (ih (k + 1))
          (mul_nonneg hz'.le (sub_nonneg.mpr (hp k)))
        rw [pow_succ]
        linarith only [ha, hc, hrec]
  rw [← uniformStart (envelope p z) (fun j ↦ z * p j / (1 - z * (1 - p j)))
    (by rw [envelope]) (envelope_step p z) n, le_div_iff₀ (by positivity),
    mul_comm, ← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ hb t i) (by positivity)

include hp in
/-- If each attempt succeeds with probability at least one half, the product
telescopes to give an explicit deadline bound, with no transform parameters. -/
theorem deadline_half (lower : ∀ k, 1 / 2 ≤ p (k + 1))
    (T : ℕ → ℕ → ℝ) (base : ∀ j, T 0 j ≤ 1) (stop : ∀ t, T t 0 ≤ 0)
    (step : ∀ t k : ℕ, T (t + 1) (k + 1) ≤
      p (k + 1) * ((∑ i ∈ range (k + 1), T t i) / (k + 1 : ℝ)) +
      (1 - p (k + 1)) * T t (k + 1)) (n t : ℕ) :
    (∑ i ∈ range (n + 1), T t i) / (n + 1 : ℝ) ≤
      ((n + 2 : ℝ) / 2) / (4 / 3 : ℝ) ^ t := by
  have retry (k : ℕ) : 4 / 3 * (1 - p (k + 1)) < 1 := by linarith [lower k]
  refine (deadline p (4 / 3) (by norm_num) hp retry T base stop step n t).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    have hpos := sub_pos.mpr (retry n)
    have hn : 0 ≤ p (n + 1) := by linarith [lower n]
    have hw : 4 / 3 * p (n + 1) / (1 - 4 / 3 * (1 - p (n + 1))) ≤ 2 := by
      rw [div_le_iff₀ hpos]
      linarith [lower n]
    refine (mul_le_mul ih (div_le_div_of_nonneg_right
      (add_le_add_right hw (n + 1 : ℝ)) (by positivity : 0 ≤ (n + 2 : ℝ)))
        (by positivity) (by positivity)).trans ?_
    push_cast
    apply le_of_eq
    field_simp

end RankTransform
