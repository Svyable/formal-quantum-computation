/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.UniversalConversion
public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.TerminalGapFamily
public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Examples

/-! # Sharpness of the conversion tariff for every tolerance in [0,1]

Prepend the actual trace-decreasing scalar measurement to each
fixed-output reset of the m-class family. Its arbitrary survival q
makes per-terminal tolerance 1−q and exact universal tolerance
1−q/m. The normalized representative input and matching output
tests supply the lower bound, and the general conversion theorem
supplies precisely the same upper bound. Thus this is sharp for
every positive finite menu size and every ε in the unit interval,
including its two endpoints.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning HorizonPruning.TerminalSeparation
open HorizonPruning.UniversalConversion HorizonPruning.Examples
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.UniversalConversion.Examples

variable (m : ℕ) [NeZero m]

/-- The retained constant reset preceded by a genuine trace-decreasing
measurement of scalar survivability r². -/
noncomputable def lossyReset (r : unitInterval) (i : Fin m) : QProg Unit 1 :=
  .qSeq (lossProgram r) (TerminalGapFamily.constantReset m i)

omit [NeZero m] in
/-- The retained effect is the full constant-reset effect times
the actual scalar Kraus survival, at every store and continuation. -/
theorem lossy_wp (r : unitInterval) (i : Fin m) (Θ : CQAssertion (Store Unit) 1)
    (σ : Store Unit) :
    (wp (lossyReset m r i) Θ σ).1 = survive r • (Θ (TerminalGapFamily.representative m i)).1 := by
  rw [lossyReset, wp_qSeq, loss_wp, resetStore, wp_assign, CQAssertion.subst_apply,
    TerminalGapFamily.retained_wp]

/-- Scaling the previous zero-loss continuation-dependent witness
gives per-terminal tolerance one minus the survival probability. -/
theorem lossy_per_terminal (r : unitInterval) (Θ : CQAssertion (Store Unit) 1) :
    ∃ w : Fin m → ℝ, w ∈ weights (Fin m) ∧
      StorewiseWitness (fun i ↦ wp (lossyReset m r i) Θ)
        (wp (TerminalGapFamily.classReset m) Θ) w (1-survive r) := by
  obtain ⟨w, hw, hdom⟩ := TerminalGapFamily.per_terminal_zero m Θ
  refine ⟨w, hw, fun σ ↦ ?_⟩
  let E := (wp (TerminalGapFamily.classReset m) Θ σ).1
  let M := mixture (fun i ↦ wp (TerminalGapFamily.constantReset m i) Θ σ) w
  have he : E ≤ 1 := (wp (TerminalGapFamily.classReset m) Θ σ).2.2
  have hM : E ≤ M := by simpa [E, M] using hdom σ
  have hscaled : mixture (fun i ↦ wp (lossyReset m r i) Θ σ) w = survive r • M := by
    simp only [mixture, lossy_wp, M, TerminalGapFamily.retained_wp, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  change E ≤ mixture (fun i ↦ wp (lossyReset m r i) Θ σ) w + (1-survive r) • 1
  rw [hscaled]
  calc
    E = survive r • E + (1-survive r) • E := by rw [← add_smul]; simp
    _ ≤ _ := add_le_add (smul_le_smul_of_nonneg_left hM (survive_nonneg r))
      (smul_le_smul_of_nonneg_left he (sub_nonneg.mpr (survive_le_one r)))

/-- The actual program stage has the advertised continuation-wise
tolerance one minus survivability. -/
noncomputable def lossyStage (r : unitInterval) : Stage Unit 1 (Fin m) where
  original := TerminalGapFamily.classReset m
  retained := lossyReset m r
  tolerance := 1-survive r
  nonneg := sub_nonneg.mpr (survive_le_one r)
  uniform Θ := by
    obtain ⟨w, hw, hdom⟩ := lossy_per_terminal m r Θ
    exact ⟨w, hw.1, hw.2, hdom⟩

/-- Matching normalized input/output tests succeed exactly with the
scalar survival q when the chosen output matches, and zero otherwise. -/
theorem lossy_test (r : unitInterval) (i j : Fin m) :
    expect (TerminalGapFamily.prepared m j)
      (wp (lossyReset m r i) (TerminalGapFamily.outputTest m j)) =
      survive r * (if i = j then 1 else 0) := by
  have hh := expect_eq_mul_of_apply_eq_smul (TerminalGapFamily.prepared m j) (survive r)
    (Θ := wp (lossyReset m r i) (TerminalGapFamily.outputTest m j))
    (Ψ := wp (TerminalGapFamily.constantReset m i) (TerminalGapFamily.outputTest m j))
    (fun σ ↦ by rw [lossy_wp, TerminalGapFamily.retained_wp])
  rw [TerminalGapFamily.retained_test] at hh
  exact hh

/-- Matching tests force q*w(j)+δ≥1 on every class for a universal law.
The summed inequality gives the exact lower tariff. -/
theorem lossy_universal_lower (r : unitInterval) (w : Fin m → ℝ)
    (hw : w ∈ weights (Fin m)) (δ : ℝ)
    (h : UniversalWitness (lossyReset m r) (TerminalGapFamily.classReset m) w δ) :
    1 - survive r/(m : ℝ) ≤ δ := by
  have hh (j : Fin m) : 1 ≤ w j * survive r + δ := by
    have ht := weighted_loss (fun i ↦ wp (lossyReset m r i) (TerminalGapFamily.outputTest m j))
      (wp (TerminalGapFamily.classReset m) (TerminalGapFamily.outputTest m j))
      w hw.1 hw.2 δ (h (TerminalGapFamily.outputTest m j)) (TerminalGapFamily.prepared m j)
    rw [TerminalGapFamily.original_test, TerminalGapFamily.prepared_trace] at ht
    simpa [lossy_test, mul_ite, Finset.sum_ite_eq'] using ht
  have hs : (∑ _ : Fin m, (1 : ℝ)) ≤ ∑ j : Fin m, (w j * survive r + δ) :=
    Finset.sum_le_sum fun j _ ↦ hh j
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at hs
  have hp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have he : (m : ℝ) * (1-survive r/(m : ℝ)) = (m : ℝ) - survive r := by field_simp [hp.ne']
  by_contra! hlt
  have hmul := mul_lt_mul_of_pos_left hlt hp
  rw [he] at hmul
  linarith only [hs, hmul]

/-- Exact universal threshold for the actual lossy program family:
the general theorem attains the same tariff as the lower test. -/
theorem lossy_universal_threshold (r : unitInterval) (δ : ℝ) :
    (∃ w : Fin m → ℝ, w ∈ weights (Fin m) ∧
      UniversalWitness (lossyReset m r) (TerminalGapFamily.classReset m) w δ) ↔
      1 - survive r/(m : ℝ) ≤ δ := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact lossy_universal_lower m r w hw δ h
  · intro h
    refine ⟨uniformLaw, uniformLaw_mem, fun Θ σ ↦ ?_⟩
    have hu := uniform_conversion (lossyReset m r) (TerminalGapFamily.classReset m)
      (1-survive r) (lossy_per_terminal m r)
    have he : tariff (Fintype.card (Fin m)) (1-survive r) = 1-survive r/(m : ℝ) := by
      simp [tariff, Fintype.card_fin]
    rw [he] at hu
    exact (hu Θ σ).trans (by gcongr)

/-- Genuine sharpness for *every* prescribed ε in the unit interval
and every positive m, including ε=0 and ε=1. The amplitude is obtained
from the already-certified scalar survival realization, and the
same actual program family witnesses the precise threshold. -/
theorem sharp_all_tolerances (ε : unitInterval) :
    ∃ r : unitInterval, survive r = 1-(ε : ℝ) ∧
      (∀ Θ : CQAssertion (Store Unit) 1, ∃ w : Fin m → ℝ, w ∈ weights (Fin m) ∧
        StorewiseWitness (fun i ↦ wp (lossyReset m r i) Θ)
          (wp (TerminalGapFamily.classReset m) Θ) w (ε : ℝ)) ∧
      (∀ δ : ℝ, (∃ w : Fin m → ℝ, w ∈ weights (Fin m) ∧
        UniversalWitness (lossyReset m r) (TerminalGapFamily.classReset m) w δ) ↔
        tariff m (ε : ℝ) ≤ δ) := by
  let q : unitInterval := ⟨1-(ε : ℝ), sub_nonneg.mpr ε.2.2, by linarith [ε.2.1]⟩
  obtain ⟨r, hr⟩ := survive_realize q
  change survive r = 1-(ε : ℝ) at hr
  have he : 1-survive r = (ε : ℝ) := by rw [hr]; ring
  refine ⟨r, hr, fun Θ ↦ ?_, fun δ ↦ ?_⟩
  · simpa only [he] using lossy_per_terminal m r Θ
  · rw [lossy_universal_threshold, hr]
    rfl

omit [NeZero m] in
/-- Zero continuation-wise loss can still incur the full cardinality tax. -/
theorem tariff_zero : tariff m 0 = 1-1/(m : ℝ) := by simp [tariff]

omit [NeZero m] in
/-- At error one the sharp universal tariff is exactly one. -/
theorem tariff_one : tariff m 1 = 1 := by simp [tariff]

end HorizonPruning.UniversalConversion.Examples
