/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized
public import QuantumComputation.QuantumHoareLogic.PruningTransport.Examples

/-! # A uniform mixed path is strictly better than any uniform fixed path -/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning HorizonPruning.Randomized
open PruningTransport.Examples
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.Randomized.Examples

/-- A program passes exactly one of two complementary recorded store classes. -/
def guardAction (i : Fin 2) : QProg Unit 1 :=
  .qIf (fun σ ↦ i = storeAction σ) .skip .abort

theorem guard_wp (i : Fin 2) (Θ : CQAssertion (Store Unit) 1) (σ : Store Unit) :
    wp (guardAction i) Θ σ = if i = storeAction σ then Θ σ else ⊥ := by
  rw [guardAction, wp_qIf, wp_skip, wp_abort]
  by_cases h : i = storeAction σ <;> simp [h]

/-- Every continuation of identity is covered at tolerance one half by
mixing the two complementary guards with equal probability. -/
noncomputable def guardedStage : Stage Unit 1 (Fin 2) where
  original := .skip
  retained := guardAction
  tolerance := 1/2
  nonneg := by norm_num
  uniform Θ := by
    refine ⟨fun _ ↦ 1/2, fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two], ?_⟩
    intro σ
    rw [wp_skip]
    let E := (Θ σ).1
    have he : E ≤ 1 := (Θ σ).2.2
    have hE : E ≤ (1/2 : ℝ) • E + (1/2 : ℝ) • 1 := by
      calc
        E = (1/2 : ℝ) • E + (1/2 : ℝ) • E := by
          rw [← add_smul]
          norm_num
        _ ≤ _ := add_le_add_left
          (smul_le_smul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 1/2)) _
    have hc : storeAction σ = 0 ∨ storeAction σ = 1 := by
      generalize storeAction σ = k
      fin_cases k <;> simp
    rcases hc with h | h <;>
      simpa [mixture, Fin.sum_univ_two, guard_wp, h, E] using hE

/-- A fair one-stage product law, fixed before seeing the input state. -/
noncomputable def fairLaw : Law [guardedStage] :=
  .cons (fun _ ↦ 1/2) (fun _ ↦ by norm_num) (by norm_num [Fin.sum_univ_two]) .nil

theorem guard_wp_top (i : Fin 2) :
    wp (guardAction i) (⊤ : CQAssertion (Store Unit) 1) = storeMenu i := by
  funext σ
  simp [guard_wp, storeMenu]

/-- On either actual single-store half-mass input, the law achieves the
bound with equality. The same law is used for both inputs. -/
theorem fair_law_sharp (j : Fin 2) :
    fairLaw.average (fun p ↦ expect (branchAt j) (sequenceWP p.programs ⊤)) = 1/4 ∧
    fairLaw.average (fun p ↦ p.traceLedger (branchAt j)) = 1/4 := by
  constructor
  · change (∑ i : Fin 2, (1/2 : ℝ) * expect (branchAt j) (wp (guardAction i) ⊤)) = _
    fin_cases j <;> norm_num [Fin.sum_univ_two, guard_wp_top, branchAt_score]
  · change (∑ _ : Fin 2, (1/2 : ℝ) * ((1/2 : ℝ) * ((branchAt j).trace : ℝ) + 0)) = _
    norm_num [Fin.sum_univ_two, branchAt_trace]

/-- Every fixed retained action loses all acceptance on one of the two
actual input stores. Its uniform tolerance cannot be one half.
The mixture certificate is not a single deterministic universal action. -/
theorem no_common_guard (i : Fin 2) :
    ∃ j : Fin 2, expect (branchAt j) (wp (.skip : QProg Unit 1) ⊤) >
      expect (branchAt j) (wp (guardAction i) ⊤) + (1/2 : ℝ) * (branchAt j).trace := by
  fin_cases i
  · refine ⟨1, ?_⟩
    norm_num [wp_skip, expect_top, guard_wp_top, branchAt_score, branchAt_trace]
  · refine ⟨0, ?_⟩
    norm_num [wp_skip, expect_top, guard_wp_top, branchAt_score, branchAt_trace]

end HorizonPruning.Randomized.Examples
