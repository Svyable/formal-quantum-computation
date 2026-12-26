/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.UniversalConversion

/-! # Universal conversion for heterogeneous finite horizons

Compose existing native Stage certificates even when their finite
menu types differ. Their continuation-wise tolerances add (capped at
one); the finite menu of complete paths is a Cartesian product.
The uniform law on complete paths is therefore universal across
terminal assertions and stores at tariff 1−(1−min(1,Σεᵢ))/∏mᵢ.
No new program syntax or semantics is introduced.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning
open HorizonPruning.TerminalSeparation HorizonPruning.UniversalConversion
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.Heterogeneous

variable {Var : Type} {d : ℕ} [DecidableEq Var] [NeZero d]
variable {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- A complete two-stage path is one actual sequential program. -/
def pairProgram (s : Stage Var d ι) (t : Stage Var d κ)
    (p : ι × κ) : QProg Var d :=
  .qSeq (s.retained p.1) (t.retained p.2)

omit [Nonempty ι] [Nonempty κ] in
/-- The independent product of two probability laws is a law on the
Cartesian product of the two menus. -/
theorem pair_weights (w : ι → ℝ) (v : κ → ℝ) (hw : w ∈ weights ι) (hv : v ∈ weights κ) :
    (fun p : ι × κ ↦ w p.1 * v p.2) ∈ weights (ι × κ) := by
  refine ⟨fun p ↦ mul_nonneg (hw.1 p.1) (hv.1 p.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hv.2, mul_one, hw.2]

omit [Nonempty ι] [Nonempty κ] in
/-- Explicit continuation-wise witness for the real sequential
program. The two tolerances add. No common action types are needed. -/
theorem pair_per_terminal (s : Stage Var d ι) (t : Stage Var d κ)
    (Θ : CQAssertion (Store Var) d) :
    ∃ w : ι × κ → ℝ, w ∈ weights (ι × κ) ∧
      StorewiseWitness (fun p ↦ wp (pairProgram s t p) Θ)
        (wp (.qSeq s.original t.original) Θ) w (s.tolerance + t.tolerance) := by
  obtain ⟨w, hw, hws, hdom⟩ := s.uniform (wp t.original Θ)
  obtain ⟨v, hv, hvs, hdom'⟩ := t.uniform Θ
  have hAll (Δ : CQState (Store Var) d) :
      expect Δ (wp (.qSeq s.original t.original) Θ) ≤
        (∑ p : ι × κ, (w p.1 * v p.2) * expect Δ (wp (pairProgram s t p) Θ)) +
          (s.tolerance + t.tolerance) * (Δ.trace : ℝ) := by
    have hs := weighted_loss (fun i ↦ wp (s.retained i) (wp t.original Θ))
      (wp s.original (wp t.original Θ)) w hw hws s.tolerance hdom Δ
    have ht (i : ι) := wp_weighted_loss_input (s.retained i)
      (fun j ↦ wp (t.retained j) Θ) (wp t.original Θ) v hv hvs t.tolerance t.nonneg hdom' Δ
    have hsum : (∑ i, w i * expect Δ (wp (s.retained i) (wp t.original Θ))) ≤
        ∑ i, w i * ((∑ j, v j * expect Δ (wp (s.retained i) (wp (t.retained j) Θ))) +
          t.tolerance * (Δ.trace : ℝ)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ht i) (hw i)
    have heq : (∑ i, w i * (∑ j, v j *
        expect Δ (wp (s.retained i) (wp (t.retained j) Θ)))) =
        ∑ p : ι × κ, (w p.1 * v p.2) * expect Δ (wp (pairProgram s t p) Θ) := by
      rw [Fintype.sum_prod_type]
      simp only [pairProgram, wp_qSeq, Finset.mul_sum, mul_assoc]
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    rw [← Finset.sum_mul, hws, one_mul, heq] at hsum
    rw [wp_qSeq, add_mul]
    linarith only [hs, hsum]
  refine ⟨fun p ↦ w p.1 * v p.2, pair_weights w v ⟨hw, hws⟩ ⟨hv, hvs⟩,
    fun σ ↦ sub_nonneg.mp ?_⟩
  apply nonneg_of_normalized_tests
  intro ρ hρ
  have hh := hAll (pointState σ ρ)
  simp only [expect_pointState, trace_pointState, hρ, NNReal.coe_one, mul_one, score] at hh
  have ht : ρ.1.trace = 1 := by
    have he := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hρ
    simpa using he
  rw [HermitianMat.inner_sub_right, HermitianMat.inner_add_left, HermitianMat.inner_smul_left,
    HermitianMat.one_inner, ht, mul_one]
  simp only [mixture, sum_inner, HermitianMat.inner_smul_left]
  linarith only [hh]

/-- The composition of two native stages is again a native stage. The
new menu consists of actual complete paths and its tolerance is the
capped sum of the two original tolerances. -/
noncomputable def composeStage (s : Stage Var d ι) (t : Stage Var d κ) :
    Stage Var d (ι × κ) where
  original := .qSeq s.original t.original
  retained := pairProgram s t
  tolerance := min 1 (s.tolerance + t.tolerance)
  nonneg := le_min zero_le_one (add_nonneg s.nonneg t.nonneg)
  uniform Θ := by
    by_cases h : s.tolerance + t.tolerance ≤ 1
    · obtain ⟨w, hw, hdom⟩ := pair_per_terminal s t Θ
      exact ⟨w, hw.1, hw.2, by simpa only [min_eq_right h] using hdom⟩
    · refine ⟨uniformLaw, (uniformLaw_mem (ι := ι × κ)).1, (uniformLaw_mem (ι := ι × κ)).2,
        ?_⟩
      simpa only [min_eq_left (le_of_lt (lt_of_not_ge h))] using
        uniform_one (pairProgram s t) (.qSeq s.original t.original) Θ

/-- The optimal generic one-menu conversion theorem consumed on the
actual product menu of two sequential programs. -/
theorem pair_uniform_tariff (s : Stage Var d ι) (t : Stage Var d κ) :
    UniversalWitness (pairProgram s t) (.qSeq s.original t.original) uniformLaw
      (tariff (Fintype.card ι * Fintype.card κ) (min 1 (s.tolerance + t.tolerance))) := by
  have h := uniform_conversion (composeStage s t).retained (composeStage s t).original
    (composeStage s t).tolerance (fun Θ ↦ by
      obtain ⟨w, hw, hsum, hd⟩ := (composeStage s t).uniform Θ
      exact ⟨w, ⟨hw, hsum⟩, hd⟩)
  simpa only [composeStage, Fintype.card_prod] using h

/-- Package the existing Stage together with its finite nonempty menu
type. This allows a list of heterogeneous menu types without changing
the native Stage or QProg syntax. -/
structure PackedStage (Var : Type) (d : ℕ) [DecidableEq Var] [NeZero d] where
  /-- The stage's own action index type. -/
  Menu : Type
  /-- Its native finite enumeration. -/
  [finite : Fintype Menu]
  /-- There is at least one retained action. -/
  [nonempty : Nonempty Menu]
  /-- The genuine stage certificate. -/
  stage : Stage Var d Menu

attribute [instance] PackedStage.finite PackedStage.nonempty

/-- The finite Cartesian product of every stage's own menu. -/
def PathMenu : List (PackedStage Var d) → Type
  | [] => Unit
  | p :: ps => p.Menu × PathMenu ps

/-- Native finite enumeration of the complete Cartesian menu. -/
@[instance_reducible] noncomputable def pathFintype :
    (ps : List (PackedStage Var d)) → Fintype (PathMenu ps)
  | [] => inferInstanceAs (Fintype Unit)
  | p :: ps =>
    letI := pathFintype ps
    inferInstanceAs (Fintype (p.Menu × PathMenu ps))

/-- A product of nonempty stage menus is nonempty. -/
theorem pathNonempty : (ps : List (PackedStage Var d)) → Nonempty (PathMenu ps)
  | [] => inferInstanceAs (Nonempty Unit)
  | p :: ps =>
    let _ := pathNonempty ps
    inferInstanceAs (Nonempty (p.Menu × PathMenu ps))

attribute [instance] pathFintype pathNonempty

/-- Product of the actual finite menu cardinalities; the empty product
is one. -/
def menuSize : List (PackedStage Var d) → ℕ
  | [] => 1
  | p :: ps => Fintype.card p.Menu * menuSize ps

/-- Sum of the original continuation-wise tolerances. -/
noncomputable def totalTolerance : List (PackedStage Var d) → ℝ
  | [] => 0
  | p :: ps => p.stage.tolerance + totalTolerance ps

theorem totalTolerance_nonneg (ps : List (PackedStage Var d)) : 0 ≤ totalTolerance ps := by
  induction ps with
  | nil => simp [totalTolerance]
  | cons p ps ih => exact add_nonneg p.stage.nonneg ih

theorem pathMenu_card (ps : List (PackedStage Var d)) :
    Fintype.card (PathMenu ps) = menuSize ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change Fintype.card (p.Menu × PathMenu ps) = Fintype.card p.Menu * menuSize ps
    rw [Fintype.card_prod, ih]

/-- The empty horizon is the actual skip program with one retained skip
and zero tolerance. -/
noncomputable def emptyStage : Stage Var d Unit where
  original := .skip
  retained := fun _ ↦ .skip
  tolerance := 0
  nonneg := le_rfl
  uniform Θ := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun σ ↦ ?_⟩
    simp [mixture]

/-- Native repeated sequential composition on the actual heterogeneous
complete-path menu; the recursive base is the real skip program. -/
noncomputable def compose : (ps : List (PackedStage Var d)) → Stage Var d (PathMenu ps)
  | [] => emptyStage
  | p :: ps => composeStage p.stage (compose ps)

theorem compose_original_cons (p : PackedStage Var d) (ps : List (PackedStage Var d)) :
    (compose (p :: ps)).original = .qSeq p.stage.original (compose ps).original := rfl

theorem compose_retained_cons (p : PackedStage Var d) (ps : List (PackedStage Var d))
    (path : PathMenu (p :: ps)) :
    (compose (p :: ps)).retained path =
      .qSeq (p.stage.retained path.1) ((compose ps).retained path.2) := rfl

theorem compose_tolerance (ps : List (PackedStage Var d)) :
    (compose ps).tolerance = min 1 (totalTolerance ps) := by
  induction ps with
  | nil => norm_num [compose, emptyStage, totalTolerance]
  | cons p ps ih =>
    change min 1 (p.stage.tolerance + (compose ps).tolerance) =
      min 1 (p.stage.tolerance + totalTolerance ps)
    rw [ih]
    by_cases h : totalTolerance ps ≤ 1
    · rw [min_eq_right h]
    · have ht : 1 ≤ totalTolerance ps := le_of_lt (lt_of_not_ge h)
      rw [min_eq_left ht, min_eq_left (by linarith [p.stage.nonneg]),
        min_eq_left (by linarith [p.stage.nonneg])]

/-- Arbitrary finite heterogeneous horizon theorem. One uniform law
over the complete Cartesian menu is universal over all continuation
effects and all stores, with capped additive budget divided through
the whole-menu conversion tariff. -/
theorem heterogeneous_uniform_tariff (ps : List (PackedStage Var d)) :
    UniversalWitness (compose ps).retained (compose ps).original uniformLaw
      (tariff (menuSize ps) (min 1 (totalTolerance ps))) := by
  have h := uniform_conversion (compose ps).retained (compose ps).original (compose ps).tolerance
    (fun Θ ↦ by
      obtain ⟨w, hw, hsum, hd⟩ := (compose ps).uniform Θ
      exact ⟨w, ⟨hw, hsum⟩, hd⟩)
  rw [pathMenu_card, compose_tolerance] at h
  exact h

end HorizonPruning.Heterogeneous
