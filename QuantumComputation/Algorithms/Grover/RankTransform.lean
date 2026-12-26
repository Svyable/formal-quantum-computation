module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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

end RankTransform
