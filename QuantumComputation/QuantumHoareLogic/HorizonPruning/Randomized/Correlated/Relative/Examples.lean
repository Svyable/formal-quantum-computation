/-
Copyright 2026 Sven Hardy Benson.
Licensed under the Apache-2.0 license; see LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.Relative
public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.UniversalConversion.Examples

/-! # Actual scalar Kraus clients of relative product coverage

The scalar measurement program preserves a specified fraction of
every continuation, not merely a bounded absolute error. Its true
relative factor is r². Sequential scalar survival and the lossy
class reset from the universal conversion family exercise the new
multiplicative rule, including the exact survival product.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning HorizonPruning.Relative
open HorizonPruning.Heterogeneous HorizonPruning.TerminalSeparation
open HorizonPruning.UniversalConversion
open HorizonPruning.Examples
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.Relative.Examples

/-- The genuine scalar Kraus stage satisfies the relative premise:
its effect is exactly its survival times the original effect. -/
theorem scalar_relative (r : unitInterval) : RelativeCoverage (scalarStage r) (survive r) := by
  intro Θ
  refine ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, by simp⟩, fun σ ↦ ?_⟩
  simp [scalarStage, mixture, loss_wp]

/-- The lossy class-reset family also satisfies the relative premise,
with the same actual scalar survival factor. -/
theorem lossy_relative (m : ℕ) [NeZero m] (r : unitInterval) :
    RelativeCoverage (UniversalConversion.Examples.lossyStage m r) (survive r) := by
  intro Θ
  obtain ⟨w, hw, hdom⟩ := TerminalGapFamily.per_terminal_zero m Θ
  refine ⟨w, hw, fun σ ↦ ?_⟩
  let M := mixture (fun i ↦ wp (TerminalGapFamily.constantReset m i) Θ σ) w
  have he : (wp (TerminalGapFamily.classReset m) Θ σ).1 ≤ M := by
    simpa [M] using hdom σ
  have hm : mixture (fun i ↦ wp (UniversalConversion.Examples.lossyReset m r i) Θ σ) w =
      survive r • M := by
    simp only [mixture, UniversalConversion.Examples.lossy_wp, M,
      TerminalGapFamily.retained_wp, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  change survive r • (wp (TerminalGapFamily.classReset m) Θ σ).1 ≤ _
  change _ ≤ mixture (fun i ↦ wp (UniversalConversion.Examples.lossyReset m r i) Θ σ) w
  rw [hm]
  exact smul_le_smul_of_nonneg_left he (survive_nonneg r)

/-- Different menu types in the actual relative composition theorem:
one scalar Kraus stage, followed by m lossy class resets. -/
theorem scalar_lossy_product (m : ℕ) [NeZero m] (r t : unitInterval) :
    UniversalWitness (pairProgram (scalarStage r) (UniversalConversion.Examples.lossyStage m t))
      (.qSeq (scalarStage r).original (UniversalConversion.Examples.lossyStage m t).original)
      uniformLaw (1-survive r*survive t/(m : ℝ)) := by
  let s := scalarStage r
  let s' := UniversalConversion.Examples.lossyStage m t
  have hr := pair_relative s s' (survive r) (survive t)
    (survive_nonneg r) (survive_le_one r) (survive_nonneg t) (survive_le_one t)
    (scalar_relative r) (lossy_relative m t)
  have hq : survive r * survive t ≤ 1 := calc
    _ ≤ 1 * survive t := mul_le_mul_of_nonneg_right (survive_le_one r) (survive_nonneg t)
    _ ≤ 1 := by simpa using survive_le_one t
  have hh := relative_universal (composeStage s s') (survive r*survive t) hq hr
  simpa only [composeStage, s, s', Fintype.card_prod, Fintype.card_fin, one_mul] using hh

/-- Two actual scalar stages attain the product formula exactly on
the final identity effect, for every normalized input and every pair
of survivals. This is the positive control for the relative premise. -/
theorem scalar_pair_exact (r t : unitInterval) (Δ : CQState (Store Unit) 1)
    (hΔ : Δ.trace = 1) :
    expect Δ (wp (.qSeq (scalarStage r).original (scalarStage t).original) ⊤) -
      expect Δ (wp (pairProgram (scalarStage r) (scalarStage t) (0,0)) ⊤) =
      1-survive r*survive t := by
  have h₀ := scalar_original_accept [r,t] Δ
  have h₁ := scalar_retained_accept [r,t] Δ
  change expect Δ (wp resetStore (wp resetStore ⊤)) = (Δ.trace : ℝ) at h₀
  change expect Δ (wp (lossProgram r) (wp (lossProgram t) ⊤)) =
    (survive r * (survive t * 1)) * (Δ.trace : ℝ) at h₁
  change expect Δ (wp (.qSeq resetStore resetStore) ⊤) -
    expect Δ (wp (.qSeq (lossProgram r) (lossProgram t)) ⊤) = _
  rw [wp_qSeq, wp_qSeq, h₀, h₁, hΔ, NNReal.coe_one]
  ring

end HorizonPruning.Relative.Examples
