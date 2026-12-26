module

public import QuantumComputation.Algorithms.Grover.RankTransform
public import QuantumComputation.Algorithms.Grover.AdaptiveSearch

/-!
# Marked paths of successful Grover blocks

The window can vary with rank. The first result conditions locally on a hit.
A global conditioning on completion before a deadline would be different.
-/

@[expose] public section

namespace MultiSearch
open Finset
variable {m : ℕ}
local notation "d" => 2 ^ m

/-- The existing eight-trial block law implies a product for the entire
marked descent, started at a uniform rank in the prefix through n. -/
theorem blockTransform (rank : Fin d ≃ Fin d) (M : ℕ → ℕ) (F z : ℕ → ℝ)
    (stop : F 0 = 1)
    (hit : ∀ j, 0 < j → j < d → 0 < 1 - miss (better rank j) (M j))
    (step : ∀ j, 0 < j → j < d → F j = z j *
      (firstGain (mix (better rank j) (M j)) (gain rank j (M j) F) 8 /
        (1 - miss (better rank j) (M j))))
    (n : ℕ) (hn : n < d) :
    (∑ i ∈ range (n + 1), F i) / (n + 1 : ℝ) =
      ∏ i ∈ range n, (1 + 1 / ((i : ℝ) + 1 + 1) * (z (i + 1) - 1)) := by
  refine RankCost.uniformMarked F z stop n ?_
  intro j hj
  have h : j + 1 < d := by omega
  rw [step _ (by omega) h, blockUniform rank h.le (by omega) _ _ (hit _ (by omega) h)]
  push_cast
  rfl

/-- One block per visited positive rank, stopping unsuccessfully on a miss.
The formula includes zero hit probabilities and arbitrary trial counts.
F is the completion probability under this first-hit recurrence. -/
theorem completionProduct (rank : Fin d ≃ Fin d) (M trials : ℕ → ℕ) (F : ℕ → ℝ)
    (stop : F 0 = 1)
    (step : ∀ j, 0 < j → j < d → F j =
      firstGain (mix (better rank j) (M j)) (gain rank j (M j) F) (trials j))
    (n : ℕ) (hn : n < d) :
    (∑ i ∈ range (n + 1), F i) / (n + 1 : ℝ) =
      ∏ i ∈ range n, (1 - (1 - mix (better rank (i + 1)) (M (i + 1))) ^ trials (i + 1) /
        ((i : ℝ) + 1 + 1)) := by
  let z := fun j ↦ 1 - (1 - mix (better rank j) (M j)) ^ trials j
  have hs : ∀ j < n, F (j + 1) = z (j + 1) *
      ((∑ i ∈ range (j + 1), F i) / (j + 1 : ℝ)) := by
    intro j hj
    have h : j + 1 < d := by omega
    rw [step _ (by omega) h, gain_eq rank h.le (by omega), firstGain_eq]
    push_cast
    rfl
  rw [RankCost.uniformMarked F z stop n hs]
  apply prod_congr rfl
  intro i _
  unfold z
  ring

end MultiSearch
