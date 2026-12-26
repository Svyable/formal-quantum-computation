/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.TerminalSeparation

/-! # A family approaching maximal universal-terminal loss

For every positive number m of output classes, a one-dimensional
CQ program preserves its input class while the m retained programs
reset to a constant class. For each specified terminal effect one
retained action dominates at zero tolerance, uniformly in input.
But one fixed law over every terminal effect needs and suffices at
tolerance 1−1/m. Thus the quantifier error can approach the entire
normalized input mass. No arbitrary-channel comparison is asserted.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning HorizonPruning.TerminalSeparation
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.TerminalGapFamily

variable (m : ℕ) [NeZero m]

/-- Every integer store is assigned a class in the finite nonempty range. -/
def classOf (σ : Store Unit) : Fin m :=
  ⟨(σ ()).toNat % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

/-- The representative store of a class. -/
def representative (j : Fin m) : Store Unit := fun _ ↦ j.val

theorem class_representative (j : Fin m) :
    classOf m (representative m j) = j := by
  apply Fin.ext
  simp [classOf, representative, Nat.mod_eq_of_lt j.isLt]

/-- Actual original program: write the input's finite class label. -/
def classReset : QProg Unit 1 :=
  .assign () (fun σ ↦ (classOf m σ).val)

/-- The retained program that writes the specified constant class. -/
def constantReset (i : Fin m) : QProg Unit 1 :=
  .assign () (fun _ ↦ i.val)

theorem original_wp (Θ : CQAssertion (Store Unit) 1) (σ : Store Unit) :
    wp (classReset m) Θ σ = Θ (representative m (classOf m σ)) := by
  rw [classReset, wp_assign, CQAssertion.subst_apply]
  congr 1

omit [NeZero m] in
theorem retained_wp (i : Fin m) (Θ : CQAssertion (Store Unit) 1) (σ : Store Unit) :
    wp (constantReset m i) Θ σ = Θ (representative m i) := by
  rw [constantReset, wp_assign, CQAssertion.subst_apply]
  congr 1

/-- Trace comparison entails Loewner comparison in the actual
one-dimensional Hermitian matrix space. -/
theorem scalar_le_of_trace_le (A B : HermitianMat (Fin 1) ℂ) (h : A.trace ≤ B.trace) :
    A ≤ B := by
  calc
    A = A.trace • 1 := scalar_trace_form A
    _ ≤ B.trace • (1 : HermitianMat (Fin 1) ℂ) :=
      smul_le_smul_of_nonneg_right h zero_le_one
    _ = B := (scalar_trace_form B).symm

omit [NeZero m] in
theorem single_reset_mix (j : Fin m) (Θ : CQAssertion (Store Unit) 1) (σ : Store Unit) :
    mixture (fun i ↦ wp (constantReset m i) Θ σ) (Pi.single j 1) =
      (Θ (representative m j)).1 := by
  simp [mixture, Pi.single_apply, Finset.sum_ite_eq', retained_wp]

/-- For every terminal effect there is a common zero-loss law,
independently of the input store. A maximizing scalar output effect
certifies every input class at once. -/
theorem per_terminal_zero (Θ : CQAssertion (Store Unit) 1) :
    ∃ w : Fin m → ℝ, w ∈ weights (Fin m) ∧
      StorewiseWitness (fun i ↦ wp (constantReset m i) Θ) (wp (classReset m) Θ) w 0 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (fun i ↦ (Θ (representative m i)).1.trace)
  have hmax (i : Fin m) : (Θ (representative m i)).1.trace ≤
      (Θ (representative m j)).1.trace := by
    have h := Finset.le_sup' (fun i ↦ (Θ (representative m i)).1.trace) (Finset.mem_univ i)
    rwa [hj] at h
  refine ⟨Pi.single j 1, weights_single _, fun σ ↦ ?_⟩
  rw [single_reset_mix, original_wp, zero_smul, add_zero]
  exact scalar_le_of_trace_le _ _ (hmax (classOf m σ))

/-- Native finite-horizon stage with an arbitrary number of retained
programs writing a fixed class, at continuation-wise tolerance zero. -/
noncomputable def resetStage : Stage Unit 1 (Fin m) where
  original := classReset m
  retained := constantReset m
  tolerance := 0
  nonneg := le_rfl
  uniform Θ := by
    obtain ⟨w, hw, hdom⟩ := per_terminal_zero m Θ
    exact ⟨w, hw.1, hw.2, hdom⟩

/-- Actual normalized CQ preparation at the representative input store. -/
noncomputable def prepared (j : Fin m) : CQState (Store Unit) 1 :=
  pointState (representative m j) (PartialDensityOperator.single 0 1)

omit [NeZero m] in
theorem prepared_trace (j : Fin m) : (prepared m j).trace = 1 := by
  simp [prepared, trace_pointState, PartialDensityOperator.trace_single]

/-- Test whether the output belongs to the specified class. -/
noncomputable def outputTest (j : Fin m) : CQAssertion (Store Unit) 1 :=
  fun σ ↦ if classOf m σ = j then ⊤ else ⊥

theorem original_test (j : Fin m) :
    expect (prepared m j) (wp (classReset m) (outputTest m j)) = 1 := by
  rw [prepared, expect_pointState, original_wp, class_representative]
  simp [outputTest, class_representative, score, PartialDensityOperator.single,
    HermitianMat.one_inner]

theorem retained_test (i j : Fin m) :
    expect (prepared m j) (wp (constantReset m i) (outputTest m j)) =
      if i = j then 1 else 0 := by
  rw [prepared, expect_pointState, retained_wp]
  by_cases h : i = j
  · simp [outputTest, class_representative, h, score, PartialDensityOperator.single,
      HermitianMat.one_inner]
  · simp [outputTest, class_representative, h, score]

/-- Every universal law loses at least one minus one over the number
of classes. The m normalized matching output tests force w(j)+δ≥1
simultaneously. -/
theorem universal_lower (w : Fin m → ℝ) (hw : w ∈ weights (Fin m)) (δ : ℝ)
    (h : UniversalWitness (constantReset m) (classReset m) w δ) :
    1 - 1/(m : ℝ) ≤ δ := by
  have hh (j : Fin m) : 1 ≤ w j + δ := by
    have ht := weighted_loss (fun i ↦ wp (constantReset m i) (outputTest m j))
      (wp (classReset m) (outputTest m j)) w hw.1 hw.2 δ
      (h (outputTest m j)) (prepared m j)
    rw [original_test, prepared_trace] at ht
    simpa [retained_test, mul_ite, Finset.sum_ite_eq'] using ht
  have hs : (∑ _ : Fin m, (1 : ℝ)) ≤ ∑ j : Fin m, (w j + δ) :=
    Finset.sum_le_sum fun j _ ↦ hh j
  simp only [Finset.sum_add_distrib, hw.2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have he : (m : ℝ) * (1 - 1/(m : ℝ)) = (m : ℝ) - 1 := by
    field_simp [hp.ne']
  by_contra! hlt
  have hmul := mul_lt_mul_of_pos_left hlt hp
  rw [he] at hmul
  linarith only [hs, hmul]

/-- One uniform prior on the m constant resets. -/
noncomputable def uniformWeights (_ : Fin m) : ℝ := 1/(m : ℝ)

theorem uniformWeights_mem : uniformWeights m ∈ weights (Fin m) := by
  refine ⟨fun _ ↦ by unfold uniformWeights; positivity, ?_⟩
  have hp : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  simp [uniformWeights, Finset.sum_const, nsmul_eq_mul, hp]

/-- Sharp universal upper bound, using positivity of the other output
effects and the fact that every terminal effect is bounded by identity. -/
theorem universal_uniform :
    UniversalWitness (constantReset m) (classReset m) (uniformWeights m) (1 - 1/(m : ℝ)) := by
  intro Θ σ
  let a : ℝ := 1/(m : ℝ)
  have hp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne m))
  have ha : 0 ≤ a := by positivity
  have ha' : a ≤ 1 := (div_le_one hp).2 hm
  let j := classOf m σ
  let E := (Θ (representative m j)).1
  have he : E ≤ 1 := (Θ (representative m j)).2.2
  have hs : a • E ≤ mixture (fun i ↦ wp (constantReset m i) Θ σ) (uniformWeights m) := by
    simp only [mixture, uniformWeights, retained_wp]
    change a • (Θ (representative m j)).1 ≤ ∑ i, a • (Θ (representative m i)).1
    exact Finset.single_le_sum (fun i _ ↦ smul_nonneg ha (Θ (representative m i)).2.1)
      (Finset.mem_univ j)
  rw [original_wp]
  change E ≤ mixture (fun i ↦ wp (constantReset m i) Θ σ) (uniformWeights m) +
    (1-a) • 1
  calc
    E = a • E + (1-a) • E := by
      rw [← add_smul, show a + (1-a) = 1 by ring, one_smul]
    _ ≤ _ := add_le_add hs (smul_le_smul_of_nonneg_left he (sub_nonneg.mpr ha'))

/-- The exact universal threshold for the entire family of programs,
with no dependence of the witness law on the terminal effect. -/
theorem universal_threshold (δ : ℝ) :
    (∃ w : Fin m → ℝ, w ∈ weights (Fin m) ∧
      UniversalWitness (constantReset m) (classReset m) w δ) ↔ 1 - 1/(m : ℝ) ≤ δ := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact universal_lower m w hw δ h
  · intro h
    refine ⟨uniformWeights m, uniformWeights_mem m, fun Θ σ ↦ ?_⟩
    exact (universal_uniform m Θ σ).trans (by gcongr)

/-- With just one class the common-law versus per-terminal gap is zero. -/
theorem singleton_universal :
    UniversalWitness (constantReset 1) (classReset 1) (uniformWeights 1) 0 := by
  simpa using universal_uniform 1

/-- The two-class family has the exact same one-half threshold as the
binary reset construction. -/
theorem two_class_threshold (δ : ℝ) :
    (∃ w : Fin 2 → ℝ, w ∈ weights (Fin 2) ∧
      UniversalWitness (constantReset 2) (classReset 2) w δ) ↔ 1/2 ≤ δ := by
  have h := universal_threshold 2 δ
  norm_num at h
  exact h

/-- The exact universal threshold can approach the full normalized
input mass arbitrarily closely, while per-terminal tolerance is zero. -/
theorem gap_approaches_one (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ 1 - ε < 1 - 1/(n : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (1/ε))
  have hp : 0 < (n : ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hn)
  have hmul : (1 : ℝ) < ε * n := by
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hn)
    linarith only [h]
  have hdiv : 1/(n : ℝ) < ε := (div_lt_iff₀ hp).2 hmul
  exact ⟨n, by exact_mod_cast hp, by linarith only [hdiv]⟩

end HorizonPruning.TerminalGapFamily
