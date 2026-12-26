/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.Global.Examples

/-! # Terminal-dependent and universal program-menu certificates differ

A one-dimensional CQ example separates the quantifiers exactly. The
original program preserves a binary store class by resetting to zero
or one. The two retained programs are constant resets. For every
terminal CQ effect there is a common action with zero loss, independent
of the input. But a single probability law fixed across *all* terminal
effects requires tolerance at least one half, attained by the fair
mixture. This is an explicit classical-in-quantum boundary, not a claim
about advantage for arbitrary quantum channels.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning
open PruningTransport.Examples HorizonPruning.Global.Examples
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.TerminalSeparation

/-- One fixed law certifies the replacement of an original program
uniformly over all terminal assertions and all input stores. -/
def UniversalWitness {Var : Type} {d : ℕ} {ι : Type*}
    [DecidableEq Var] [NeZero d] [Fintype ι]
    (retained : ι → QProg Var d) (original : QProg Var d) (w : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ Θ : CQAssertion (Store Var) d,
    StorewiseWitness (fun i ↦ wp (retained i) Θ) (wp original Θ) w δ

/-- A one-dimensional Hermitian matrix is exactly its real trace times
the identity; hence its Loewner order is total. -/
theorem scalar_trace_form (A : HermitianMat (Fin 1) ℂ) : A = A.trace • 1 := by
  have h : (A.trace : ℂ) = A.mat 0 0 := by
    exact (HermitianMat.trace_eq_trace_rc A).trans (by simp [Matrix.trace])
  apply HermitianMat.ext
  ext i j
  fin_cases i
  fin_cases j
  simpa [HermitianMat.mat_smul, Matrix.smul_apply] using h.symm

theorem scalar_total (A B : HermitianMat (Fin 1) ℂ) : A ≤ B ∨ B ≤ A := by
  rcases le_total A.trace B.trace with h | h
  · left
    calc
      A = A.trace • 1 := scalar_trace_form A
      _ ≤ B.trace • (1 : HermitianMat (Fin 1) ℂ) :=
        smul_le_smul_of_nonneg_right h zero_le_one
      _ = B := (scalar_trace_form B).symm
  · right
    calc
      B = B.trace • 1 := scalar_trace_form B
      _ ≤ A.trace • (1 : HermitianMat (Fin 1) ℂ) :=
        smul_le_smul_of_nonneg_right h zero_le_one
      _ = A := (scalar_trace_form A).symm

/-- A retained program writes one constant binary output to the store. -/
def constantReset (i : Fin 2) : QProg Unit 1 := .assign () (fun _ ↦ i.val)

/-- The original program writes the binary class of its own input
store; this is the identity on the two representative stores. -/
def binaryReset : QProg Unit 1 :=
  .qIf (fun σ ↦ σ () = 0) (constantReset 0) (constantReset 1)

theorem constant_wp (i : Fin 2) (Θ : CQAssertion (Store Unit) 1) (σ : Store Unit) :
    wp (constantReset i) Θ σ = Θ (storeAt i) := by
  rw [constantReset, wp_assign, CQAssertion.subst_apply]
  congr 1

theorem binary_wp (Θ : CQAssertion (Store Unit) 1) (σ : Store Unit) :
    wp binaryReset Θ σ = if σ () = 0 then Θ (storeAt 0) else Θ (storeAt 1) := by
  rw [binaryReset, wp_qIf]
  by_cases h : σ () = 0 <;> simp [h, constant_wp]

theorem single_reset_mix (i : Fin 2) (Θ : CQAssertion (Store Unit) 1)
    (σ : Store Unit) :
    mixture (fun j ↦ wp (constantReset j) Θ σ) (Pi.single i 1) = (Θ (storeAt i)).1 := by
  simp [mixture, Pi.single_apply, Finset.sum_ite_eq', constant_wp]

/-- Every terminal effect has one zero-loss common law for all stores.
The law can depend on the terminal effect, but not on the input. -/
theorem per_terminal_zero (Θ : CQAssertion (Store Unit) 1) :
    ∃ w : Fin 2 → ℝ, w ∈ weights (Fin 2) ∧
      StorewiseWitness (fun i ↦ wp (constantReset i) Θ) (wp binaryReset Θ) w 0 := by
  rcases scalar_total (Θ (storeAt 0)).1 (Θ (storeAt 1)).1 with h | h
  · refine ⟨Pi.single 1 1, weights_single _, fun σ ↦ ?_⟩
    rw [single_reset_mix]
    by_cases hh : σ () = 0
    · simpa [binary_wp, hh] using h
    · simp [binary_wp, hh]
  · refine ⟨Pi.single 0 1, weights_single _, fun σ ↦ ?_⟩
    rw [single_reset_mix]
    by_cases hh : σ () = 0
    · simp [binary_wp, hh]
    · simpa [binary_wp, hh] using h

/-- The existing continuation-wise horizon Stage interface genuinely
accepts this menu at tolerance zero. -/
noncomputable def resetStage : Stage Unit 1 (Fin 2) where
  original := binaryReset
  retained := constantReset
  tolerance := 0
  nonneg := le_rfl
  uniform Θ := by
    obtain ⟨w, hw, hdom⟩ := per_terminal_zero Θ
    exact ⟨w, hw.1, hw.2, hdom⟩

/-- The original preserves each representative input's matching output
test, with acceptance one on the normalized CQ preparation. -/
theorem original_test (j : Fin 2) :
    expect (fullInput j) (wp binaryReset (storeMenu j)) = 1 := by
  rw [fullInput, expect_pointState, binary_wp]
  fin_cases j <;>
    norm_num [storeAt, storeMenu, storeAction, score, PartialDensityOperator.single,
      HermitianMat.one_inner]

/-- A constant reset succeeds on the matching output test exactly when
its chosen binary output is that test's label. -/
theorem retained_test (i j : Fin 2) :
    expect (fullInput j) (wp (constantReset i) (storeMenu j)) =
      if i = j then 1 else 0 := by
  rw [fullInput, expect_pointState, constant_wp]
  unfold storeMenu
  rw [storeAction_at]
  by_cases h : i = j
  · subst i
    simp [score, PartialDensityOperator.single, HermitianMat.one_inner]
  · simp [h, Ne.symm h, score]

/-- Any single prior valid for every terminal effect must lose at least
one half: the two normalized matching output tests force w(j)+δ≥1. -/
theorem universal_lower (w : Fin 2 → ℝ) (hw : w ∈ weights (Fin 2)) (δ : ℝ)
    (h : UniversalWitness constantReset binaryReset w δ) : 1/2 ≤ δ := by
  have hh (j : Fin 2) : 1 ≤ w j + δ := by
    have ht := weighted_loss (fun i ↦ wp (constantReset i) (storeMenu j))
      (wp binaryReset (storeMenu j)) w hw.1 hw.2 δ (h (storeMenu j)) (fullInput j)
    rw [original_test, fullInput_trace] at ht
    simpa [retained_test, mul_ite, Finset.sum_ite_eq'] using ht
  have hs : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.2
  linarith only [hh 0, hh 1, hs]

/-- One fair prior, independent of both input and terminal assertion. -/
noncomputable def fairWeights (_ : Fin 2) : ℝ := 1/2

theorem fairWeights_mem : fairWeights ∈ weights (Fin 2) :=
  ⟨fun _ ↦ by norm_num [fairWeights], by norm_num [fairWeights, Fin.sum_univ_two]⟩

/-- The fair law is a universal operator witness at exactly one half.
Only the two actual output effects' bounds between zero and identity
are used here. -/
theorem universal_fair : UniversalWitness constantReset binaryReset fairWeights (1/2) := by
  intro Θ σ
  let E₀ := (Θ (storeAt 0)).1
  let E₁ := (Θ (storeAt 1)).1
  have h₀ : 0 ≤ E₀ := (Θ (storeAt 0)).2.1
  have h₁ : 0 ≤ E₁ := (Θ (storeAt 1)).2.1
  have h₀' : E₀ ≤ 1 := (Θ (storeAt 0)).2.2
  have h₁' : E₁ ≤ 1 := (Θ (storeAt 1)).2.2
  have ha : E₀ ≤ (1/2 : ℝ) • E₀ + (1/2 : ℝ) • E₁ + (1/2 : ℝ) • 1 := by
    calc
      E₀ = (1/2 : ℝ) • E₀ + 0 + (1/2 : ℝ) • E₀ := by
        rw [add_zero, ← add_smul]
        norm_num
      _ ≤ _ := by
        gcongr
        exact smul_nonneg (by norm_num) h₁
  have hb : E₁ ≤ (1/2 : ℝ) • E₀ + (1/2 : ℝ) • E₁ + (1/2 : ℝ) • 1 := by
    calc
      E₁ = 0 + (1/2 : ℝ) • E₁ + (1/2 : ℝ) • E₁ := by
        rw [zero_add, ← add_smul]
        norm_num
      _ ≤ _ := by
        gcongr
        exact smul_nonneg (by norm_num) h₀
  have hm : mixture (fun i ↦ wp (constantReset i) Θ σ) fairWeights =
      (1/2 : ℝ) • E₀ + (1/2 : ℝ) • E₁ := by
    simp [mixture, Fin.sum_univ_two, fairWeights, constant_wp, E₀, E₁]
  rw [hm]
  by_cases h : σ () = 0
  · simpa [binary_wp, h, E₀] using ha
  · simpa [binary_wp, h, E₁] using hb

/-- Exact threshold for a common law across all possible terminal
assertions and all input stores. -/
theorem universal_threshold (δ : ℝ) :
    (∃ w : Fin 2 → ℝ, w ∈ weights (Fin 2) ∧
      UniversalWitness constantReset binaryReset w δ) ↔ 1/2 ≤ δ := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact universal_lower w hw δ h
  · intro h
    refine ⟨fairWeights, fairWeights_mem, fun Θ σ ↦ ?_⟩
    exact (universal_fair Θ σ).trans (by gcongr)

/-- The exact quantifier swap fails in the actual QProg/CQAssertion
model, even at zero tolerance and with no unknown-input observation. -/
theorem terminal_quantifier_counterexample :
    (∀ Θ : CQAssertion (Store Unit) 1,
      ∃ w : Fin 2 → ℝ, w ∈ weights (Fin 2) ∧
        StorewiseWitness (fun i ↦ wp (constantReset i) Θ) (wp binaryReset Θ) w 0) ∧
    ¬ (∃ w : Fin 2 → ℝ, w ∈ weights (Fin 2) ∧
      UniversalWitness constantReset binaryReset w 0) := by
  refine ⟨per_terminal_zero, ?_⟩
  rw [universal_threshold]
  norm_num

end HorizonPruning.TerminalSeparation
