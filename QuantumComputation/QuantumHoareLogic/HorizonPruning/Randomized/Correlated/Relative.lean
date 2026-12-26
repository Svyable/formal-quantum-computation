/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.Heterogeneous

/-! # Relative operator coverage composes multiplicatively

The additive tolerance in Stage is not a relative retention factor.
Here a separate predicate on the existing Stage requires that a
fraction q of the original weakest-precondition effect be dominated
by a common retained mixture for each continuation. For q in [0,1],
these factors multiply under the actual sequential program. After
uniformizing the complete Cartesian path menu, the universal loss
tariff is 1−(∏qᵢ)/(∏mᵢ). This is the extra premise that licenses the
multiplicative argument; it is not inferred from additive error.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning
open HorizonPruning.Heterogeneous HorizonPruning.TerminalSeparation
open HorizonPruning.UniversalConversion
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.Relative

variable {State : Type*} {d : ℕ}

/-- Scale an actual CQ assertion by a real fraction between zero and
one. The result is still an actual effect at every store. -/
noncomputable def scaleAssertion (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (Θ : CQAssertion State d) : CQAssertion State d :=
  fun σ ↦ ⟨q • (Θ σ).1, smul_nonneg hq (Θ σ).2.1, by
    calc
      _ ≤ q • (1 : HermitianMat (Fin d) ℂ) := smul_le_smul_of_nonneg_left (Θ σ).2.2 hq
      _ ≤ (1 : ℝ) • (1 : HermitianMat (Fin d) ℂ) :=
        smul_le_smul_of_nonneg_right hq' zero_le_one
      _ = 1 := one_smul _ _⟩

theorem expect_scaleAssertion (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (Θ : CQAssertion State d) (Δ : CQState State d) :
    expect Δ (scaleAssertion q hq hq' Θ) = q * expect Δ Θ :=
  expect_eq_mul_of_apply_eq_smul Δ q (fun _ ↦ rfl)

variable {ι : Type} [Fintype ι]

/-- Relative operator coverage implies relative weighted expectation
coverage for every actual input, including substates. -/
theorem relative_weighted_loss (A : ι → CQAssertion State d) (E : CQAssertion State d)
    (w : ι → ℝ) (hw : w ∈ weights ι) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hdom : ∀ σ, q • (E σ).1 ≤ mixture (fun i ↦ A i σ) w)
    (Δ : CQState State d) :
    q * expect Δ E ≤ ∑ i, w i * expect Δ (A i) := by
  have hh : StorewiseWitness A (scaleAssertion q hq hq' E) w 0 := fun σ ↦
    by simpa [scaleAssertion] using hdom σ
  have h := weighted_loss A (scaleAssertion q hq hq' E) w hw.1 hw.2 0 hh Δ
  simpa only [expect_scaleAssertion, zero_mul, add_zero] using h

variable {Var : Type} [DecidableEq Var] [NeZero d]

/-- Stronger continuation premise on the *existing* native Stage:
a nonnegative relative fraction q of the original effect is
dominated without an additive identity shift. -/
def RelativeCoverage (s : Stage Var d ι) (q : ℝ) : Prop :=
  ∀ Θ : CQAssertion (Store Var) d, ∃ w : ι → ℝ, w ∈ weights ι ∧
    ∀ σ, q • (wp s.original Θ σ).1 ≤ mixture (fun i ↦ wp (s.retained i) Θ σ) w

variable {κ : Type} [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- The relative factors multiply for two actual composed native
stages with different action menu types. -/
theorem pair_relative (s : Stage Var d ι) (t : Stage Var d κ) (q r : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : RelativeCoverage s q) (ht : RelativeCoverage t r) :
    RelativeCoverage (composeStage s t) (q*r) := by
  intro Θ
  obtain ⟨w, hw, hs'⟩ := hs (wp t.original Θ)
  obtain ⟨v, hv, ht'⟩ := ht Θ
  have hAll (Δ : CQState (Store Var) d) :
      q*r * expect Δ (wp (.qSeq s.original t.original) Θ) ≤
        ∑ p : ι × κ, (w p.1 * v p.2) * expect Δ (wp (pairProgram s t p) Θ) := by
    have hfirst := relative_weighted_loss (fun i ↦ wp (s.retained i) (wp t.original Θ))
      (wp s.original (wp t.original Θ)) w hw q hq hq' hs' Δ
    have hsecond (i : ι) :
        r * expect Δ (wp (s.retained i) (wp t.original Θ)) ≤
          ∑ j, v j * expect Δ (wp (s.retained i) (wp (t.retained j) Θ)) := by
      simpa only [expect_wp] using relative_weighted_loss
        (fun j ↦ wp (t.retained j) Θ) (wp t.original Θ) v hv r hr hr' ht'
        ((interp (s.retained i)).toStateFun Δ)
    have heq : (∑ i, w i * (∑ j, v j *
        expect Δ (wp (s.retained i) (wp (t.retained j) Θ)))) =
        ∑ p : ι × κ, (w p.1 * v p.2) * expect Δ (wp (pairProgram s t p) Θ) := by
      rw [Fintype.sum_prod_type]
      simp only [pairProgram, wp_qSeq, Finset.mul_sum, mul_assoc]
    rw [wp_qSeq]
    calc
      _ = r * (q * expect Δ (wp s.original (wp t.original Θ))) := by ring
      _ ≤ r * (∑ i, w i * expect Δ (wp (s.retained i) (wp t.original Θ))) :=
        mul_le_mul_of_nonneg_left hfirst hr
      _ = ∑ i, w i * (r * expect Δ (wp (s.retained i) (wp t.original Θ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i, w i * (∑ j, v j *
          expect Δ (wp (s.retained i) (wp (t.retained j) Θ))) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsecond i) (hw.1 i)
      _ = _ := heq
  refine ⟨fun p ↦ w p.1 * v p.2, pair_weights w v hw hv, fun σ ↦ sub_nonneg.mp ?_⟩
  apply nonneg_of_normalized_tests
  intro ρ _hρ
  have hh := hAll (pointState σ ρ)
  simp only [expect_pointState, score] at hh
  change 0 ≤ ⟪mixture (fun p ↦ wp (pairProgram s t p) Θ σ) (fun p ↦ w p.1 * v p.2) -
    (q*r) • (wp (.qSeq s.original t.original) Θ σ).1, ρ.1⟫_ℝ
  rw [HermitianMat.inner_sub_right, HermitianMat.inner_smul_left]
  simp only [mixture, sum_inner, HermitianMat.inner_smul_left]
  linarith only [hh]

/-- The uniform law retains at least q divided by the menu cardinality
in genuine operator order, simultaneously for every terminal effect. -/
theorem uniform_relative (s : Stage Var d ι) (q : ℝ) (h : RelativeCoverage s q)
    (Θ : CQAssertion (Store Var) d) (σ : Store Var) :
    (q/(Fintype.card ι : ℝ)) • (wp s.original Θ σ).1 ≤
      mixture (fun i ↦ wp (s.retained i) Θ σ) uniformLaw := by
  obtain ⟨w, hw, hdom⟩ := h Θ
  let a : ℝ := 1/(Fintype.card ι : ℝ)
  have ha : 0 ≤ a := by positivity
  have hw₁ (i : ι) : w i ≤ 1 := by
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
  have hs : mixture (fun i ↦ wp (s.retained i) Θ σ) w ≤ ∑ i, (wp (s.retained i) Θ σ).1 := by
    unfold mixture
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ (1 : ℝ) • (wp (s.retained i) Θ σ).1 :=
        smul_le_smul_of_nonneg_right (hw₁ i) (wp (s.retained i) Θ σ).2.1
      _ = _ := one_smul _ _
  calc
    _ = a • (q • (wp s.original Θ σ).1) := by
      rw [smul_smul]
      congr 1
      unfold a
      ring
    _ ≤ a • mixture (fun i ↦ wp (s.retained i) Θ σ) w :=
      smul_le_smul_of_nonneg_left (hdom σ) ha
    _ ≤ a • (∑ i, (wp (s.retained i) Θ σ).1) := smul_le_smul_of_nonneg_left hs ha
    _ = _ := by simp [a, mixture, uniformLaw, Finset.smul_sum]

/-- Relative domination supplies the universal additive tariff one
minus q divided by the complete menu cardinality. -/
theorem relative_universal (s : Stage Var d ι) (q : ℝ) (hq' : q ≤ 1)
    (h : RelativeCoverage s q) :
    UniversalWitness s.retained s.original uniformLaw (1-q/(Fintype.card ι : ℝ)) := by
  intro Θ σ
  let a : ℝ := q/(Fintype.card ι : ℝ)
  let E := (wp s.original Θ σ).1
  have hp : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hm : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Nat.one_le_of_lt (Fintype.card_pos : 0 < Fintype.card ι))
  have ha : a ≤ 1 := (div_le_one hp).2 (hq'.trans hm)
  change E ≤ mixture (fun i ↦ wp (s.retained i) Θ σ) uniformLaw + (1-a) • 1
  calc
    E = a • E + (1-a) • E := by rw [← add_smul, show a + (1-a) = 1 by ring, one_smul]
    _ ≤ _ := add_le_add (uniform_relative s q h Θ σ)
      (smul_le_smul_of_nonneg_left (wp s.original Θ σ).2.2 (sub_nonneg.mpr ha))

/-- Product of certified relative factors along an actual heterogeneous
stage list. The factors can vary between stages and lie in [0,1]. -/
noncomputable def retentionProduct (f : PackedStage Var d → unitInterval) :
    List (PackedStage Var d) → ℝ
  | [] => 1
  | p :: ps => (f p : ℝ) * retentionProduct f ps

theorem retentionProduct_bounds (f : PackedStage Var d → unitInterval)
    (ps : List (PackedStage Var d)) :
    0 ≤ retentionProduct f ps ∧ retentionProduct f ps ≤ 1 := by
  induction ps with
  | nil => simp [retentionProduct]
  | cons p ps ih =>
    change 0 ≤ (f p : ℝ) * retentionProduct f ps ∧
      (f p : ℝ) * retentionProduct f ps ≤ 1
    refine ⟨mul_nonneg (f p).2.1 ih.1, ?_⟩
    calc
      _ ≤ 1 * retentionProduct f ps := mul_le_mul_of_nonneg_right (f p).2.2 ih.1
      _ ≤ 1 := by simpa using ih.2

/-- Multiplicative relative coverage of an arbitrary heterogeneous list
of genuine native stages. -/
theorem compose_relative (ps : List (PackedStage Var d))
    (f : PackedStage Var d → unitInterval)
    (h : ∀ p ∈ ps, RelativeCoverage p.stage (f p : ℝ)) :
    RelativeCoverage (compose ps) (retentionProduct f ps) := by
  induction ps with
  | nil =>
    have hc : Fintype.card (PathMenu ([] : List (PackedStage Var d))) = 1 :=
      pathMenu_card ([] : List (PackedStage Var d))
    intro Θ
    refine ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, by simp [hc]⟩, fun σ ↦ ?_⟩
    simp [compose, emptyStage, retentionProduct, mixture, hc]
  | cons p ps ih =>
    change RelativeCoverage (composeStage p.stage (compose ps))
      ((f p : ℝ) * retentionProduct f ps)
    exact pair_relative p.stage (compose ps) (f p) (retentionProduct f ps)
      (f p).2.1 (f p).2.2 (retentionProduct_bounds f ps).1 (retentionProduct_bounds f ps).2
      (h p (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

/-- Repaired product formula under the explicit relative operator
premises: the common uniform complete-path law has additive tolerance
one minus the product of relative factors over the product of menu sizes. -/
theorem heterogeneous_relative_tariff (ps : List (PackedStage Var d))
    (f : PackedStage Var d → unitInterval)
    (h : ∀ p ∈ ps, RelativeCoverage p.stage (f p : ℝ)) :
    UniversalWitness (compose ps).retained (compose ps).original uniformLaw
      (1 - retentionProduct f ps/(menuSize ps : ℝ)) := by
  have hh := relative_universal (compose ps) (retentionProduct f ps)
    (retentionProduct_bounds f ps).2 (compose_relative ps f h)
  rw [pathMenu_card] at hh
  exact hh

end HorizonPruning.Relative
