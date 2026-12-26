/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.TerminalSeparation

/-! # A sharp finite-menu conversion tariff

A continuation-dependent common law with error ε can be converted
to a single uniform law across all terminal effects. For a menu of
m>0 programs the guaranteed tolerance is 1−(1−ε)/m, and it can
always be capped at one. The proof uses the actual positivity and
identity bound of weakest-precondition effects: every simplex
weight is at most one. No convexity of program syntax, adaptation, or
common deterministic action is required. The accompanying concrete
family attains this tariff for every ε between zero and one.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning.TerminalSeparation
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.UniversalConversion

/-- Additive normalized-loss tariff for replacing per-continuation
weights by one law, for a finite menu of the given cardinality. -/
noncomputable def tariff (m : ℕ) (ε : ℝ) : ℝ := 1 - (1-ε)/(m : ℝ)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The uniform law on a nonempty finite retained program menu. -/
noncomputable def uniformLaw (_ : ι) : ℝ := 1/(Fintype.card ι : ℝ)

theorem uniformLaw_mem : (uniformLaw : ι → ℝ) ∈ weights ι := by
  refine ⟨fun _ ↦ by unfold uniformLaw; positivity, ?_⟩
  have hp : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos : 0 < Fintype.card ι))
  simp [uniformLaw, Finset.sum_const, nsmul_eq_mul, hp]

variable {Var : Type} {d : ℕ} [DecidableEq Var] [NeZero d]

/-- The universal conversion theorem on actual QProg weakest
preconditions. Valid for any real ε satisfying the premise; in
particular the sharp useful range is 0≤ε≤1. -/
theorem uniform_conversion (retained : ι → QProg Var d) (original : QProg Var d)
    (ε : ℝ)
    (h : ∀ Θ : CQAssertion (Store Var) d, ∃ w : ι → ℝ, w ∈ weights ι ∧
      StorewiseWitness (fun i ↦ wp (retained i) Θ) (wp original Θ) w ε) :
    UniversalWitness retained original uniformLaw (tariff (Fintype.card ι) ε) := by
  intro Θ σ
  obtain ⟨w, hw, hdom⟩ := h Θ
  let E := (wp original Θ σ).1
  let A (i : ι) := (wp (retained i) Θ σ).1
  let a : ℝ := 1/(Fintype.card ι : ℝ)
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hm : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_of_lt (Fintype.card_pos : 0 < Fintype.card ι))
  have ha : 0 ≤ a := by positivity
  have ha' : a ≤ 1 := (div_le_one hp).2 hm
  have he : E ≤ 1 := (wp original Θ σ).2.2
  have hw₁ (i : ι) : w i ≤ 1 := by
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
  have hs : mixture (fun i ↦ wp (retained i) Θ σ) w ≤ ∑ i, A i := by
    change (∑ i, w i • A i) ≤ ∑ i, A i
    apply Finset.sum_le_sum
    intro i _
    calc
      w i • A i ≤ (1 : ℝ) • A i :=
        smul_le_smul_of_nonneg_right (hw₁ i) (wp (retained i) Θ σ).2.1
      _ = _ := one_smul _ _
  have hM : a • (∑ i, A i) = mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw := by
    simp [mixture, uniformLaw, Finset.smul_sum, a, A]
  have hsc : a • E ≤ mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw +
      (a*ε) • 1 := by
    calc
      a • E ≤ a • (mixture (fun i ↦ wp (retained i) Θ σ) w + ε • 1) :=
        smul_le_smul_of_nonneg_left (hdom σ) ha
      _ = a • mixture (fun i ↦ wp (retained i) Θ σ) w + (a*ε) • 1 := by
        rw [smul_add, smul_smul]
      _ ≤ a • (∑ i, A i) + (a*ε) • 1 :=
        add_le_add (smul_le_smul_of_nonneg_left hs ha) le_rfl
      _ = _ := by rw [hM]
  change E ≤ mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw +
    tariff (Fintype.card ι) ε • 1
  calc
    E = a • E + (1-a) • E := by
      rw [← add_smul, show a + (1-a) = 1 by ring, one_smul]
    _ ≤ (mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw + (a*ε) • 1) +
        (1-a) • 1 := add_le_add hsc (smul_le_smul_of_nonneg_left he (sub_nonneg.mpr ha'))
    _ = _ := by
      rw [add_assoc, ← add_smul]
      have ht : a * ε + (1-a) = tariff (Fintype.card ι) ε := by
        unfold tariff a
        ring
      rw [ht]

/-- The same uniform law always has tolerance one, even without a
continuation-wise witness. -/
theorem uniform_one (retained : ι → QProg Var d) (original : QProg Var d) :
    UniversalWitness retained original uniformLaw 1 := by
  intro Θ σ
  have h : 0 ≤ mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw := by
    unfold mixture
    exact Finset.sum_nonneg fun i _ ↦ smul_nonneg ((uniformLaw_mem (ι := ι)).1 i)
      (wp (retained i) Θ σ).2.1
  calc
    (wp original Θ σ).1 ≤ 1 := (wp original Θ σ).2.2
    _ ≤ _ := by simpa using (le_add_of_nonneg_left h :
      (1 : HermitianMat (Fin d) ℂ) ≤ mixture (fun i ↦ wp (retained i) Θ σ) uniformLaw + 1)

/-- A universally valid capped tolerance, including ε above one. -/
theorem uniform_conversion_capped (retained : ι → QProg Var d) (original : QProg Var d)
    (ε : ℝ)
    (h : ∀ Θ : CQAssertion (Store Var) d, ∃ w : ι → ℝ, w ∈ weights ι ∧
      StorewiseWitness (fun i ↦ wp (retained i) Θ) (wp original Θ) w ε) :
    UniversalWitness retained original uniformLaw (min 1 (tariff (Fintype.card ι) ε)) := by
  by_cases h' : tariff (Fintype.card ι) ε ≤ 1
  · simpa only [min_eq_right h'] using uniform_conversion retained original ε h
  · simpa only [min_eq_left (le_of_lt (lt_of_not_ge h'))] using uniform_one retained original

end HorizonPruning.UniversalConversion
