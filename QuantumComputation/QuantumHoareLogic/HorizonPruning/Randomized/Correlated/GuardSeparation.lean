/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.QuantumHoareLogic.HorizonPruning.Randomized.Correlated.Examples

/-! # Exponential cost of independent path selection

Repeat the two complementary store guards for an arbitrary positive
number of stages. The two fixed possible inputs carry trace one half.
The exact independent-law worst-test acceptance is (2^{-n-1}); one
common fair correlated choice achieves exactly one quarter, and no
correlated law exceeds it on both tests. The factor is (2^{n-1}).
This is a correlation/memory separation in the actual CQ program model,
not input observation, a physical quantum advantage, or an infinite
horizon result. Zero stages have acceptance one half under either law.
-/

@[expose] public section

open Operator EffectEnvelope PruningTransport HorizonPruning HorizonPruning.Randomized
open PruningTransport.Examples HorizonPruning.Randomized.Examples
open scoped BigOperators NNReal Matrix MatrixOrder InnerProductSpace QHLExpectation

namespace HorizonPruning.GuardSeparation

/-- A list consisting entirely of the existing complementary-guard stage. -/
abbrev Stages := List (Stage Unit 1 (Fin 2))

/-- The existing stage at every position in a repeated-guard horizon. -/
def AllGuards (ss : Stages) : Prop := ∀ s ∈ ss, s = guardedStage

/-- Probability of selecting the same specified guard at every stage
of a product law. -/
noncomputable def matchProb : {ss : Stages} → Law ss → Fin 2 → ℝ
  | _, .nil, _ => 1
  | _, .cons w _ _ tail, j => w j * matchProb tail j

theorem matchProb_nonneg {ss : Stages} (law : Law ss) (j : Fin 2) :
    0 ≤ matchProb law j := by
  induction law with
  | nil => simp [matchProb]
  | cons w hw hsum tail ih => exact mul_nonneg (hw j) ih

/-- The product of the two all-agree probabilities is bounded by
one quarter per stage, without assuming equal weights across stages. -/
theorem matchProb_pair {ss : Stages} (law : Law ss) :
    matchProb law 0 * matchProb law 1 ≤ (1/4 : ℝ)^ss.length := by
  induction law with
  | nil => norm_num [matchProb]
  | @cons s ss w hw hsum tail ih =>
    have hs : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hsum
    have hpair : w 0 * w 1 ≤ 1/4 := by nlinarith [sq_nonneg (w 0 - w 1)]
    change (w 0 * matchProb tail 0) * (w 1 * matchProb tail 1) ≤
      (1/4 : ℝ)^(ss.length + 1)
    calc
      _ = (w 0 * w 1) * (matchProb tail 0 * matchProb tail 1) := by ring
      _ ≤ (1/4 : ℝ) * (1/4 : ℝ)^ss.length :=
        mul_le_mul hpair ih
          (mul_nonneg (matchProb_nonneg tail 0) (matchProb_nonneg tail 1)) (by norm_num)
      _ = _ := by rw [pow_succ, mul_comm]

/-- At least one of the two all-agree probabilities is no larger than
the fair-product probability. -/
theorem matchProb_small {ss : Stages} (law : Law ss) :
    ∃ j : Fin 2, matchProb law j ≤ (1/2 : ℝ)^ss.length := by
  by_contra! h
  have hp : 0 < (1/2 : ℝ)^ss.length := by positivity
  have hh : (1/2 : ℝ)^ss.length * (1/2 : ℝ)^ss.length <
      matchProb law 0 * matchProb law 1 := by
    calc
      _ < (1/2 : ℝ)^ss.length * matchProb law 1 := mul_lt_mul_of_pos_left (h 1) hp
      _ ≤ _ := mul_le_mul_of_nonneg_right (h 0).le (matchProb_nonneg law 1)
  rw [← mul_pow] at hh
  norm_num at hh
  exact (not_lt_of_ge (matchProb_pair law)) hh

/-- Actual expectation after a guard on a known test store: either the
entire continuation remains, or the input is aborted. -/
theorem guard_expect (i j : Fin 2) (Θ : CQAssertion (Store Unit) 1) :
    expect (branchAt j) (wp (guardAction i) Θ) =
      if i = j then expect (branchAt j) Θ else 0 := by
  simp only [branchAt, expect_pointState, guard_wp, storeAction_at]
  by_cases h : i = j <;> simp [h, score]

/-- The product formula holds for the actual QProg continuation
expectations of any product law in a repeated-guard horizon. -/
theorem independent_accept {ss : Stages} (law : Law ss) (hs : AllGuards ss) (j : Fin 2) :
    law.average (fun p ↦ expect (branchAt j) (sequenceWP p.programs ⊤)) =
      (1/2 : ℝ) * matchProb law j := by
  induction law with
  | nil => norm_num [Law.average, matchProb, ChoicePath.programs, sequenceWP,
      expect_top, branchAt_trace]
  | @cons s ss w hw hsum tail ih =>
    have h0 : s = guardedStage := hs s (by simp)
    subst s
    have ht : AllGuards ss := fun x hx ↦ hs x (by simp [hx])
    change (∑ i, w i * tail.average (fun p ↦
      expect (branchAt j) (wp (guardAction i) (sequenceWP p.programs ⊤)))) =
      (1/2 : ℝ) * (w j * matchProb tail j)
    have he (i : Fin 2) : tail.average (fun p ↦
        expect (branchAt j) (wp (guardAction i) (sequenceWP p.programs ⊤))) =
        if i = j then (1/2 : ℝ) * matchProb tail j else 0 := by
      simp only [guard_expect]
      by_cases h : i = j
      · simp [h, ih ht]
      · simp [h, Law.average_const]
    simp only [he]
    fin_cases j <;> norm_num [Fin.sum_univ_two] <;> ring

/-- The independent worst-test upper bound at every finite horizon. -/
theorem independent_upper {ss : Stages} (law : Law ss) (hs : AllGuards ss) :
    ∃ j, law.average (fun p ↦ expect (branchAt j) (sequenceWP p.programs ⊤)) ≤
      (1/2 : ℝ) * (1/2 : ℝ)^ss.length := by
  obtain ⟨j, hj⟩ := matchProb_small law
  exact ⟨j, by rw [independent_accept law hs]; exact mul_le_mul_of_nonneg_left hj (by norm_num)⟩

/-- The fixed fair independent law on any finite list of stages. -/
noncomputable def uniformProduct : (ss : Stages) → Law ss
  | [] => .nil
  | _ :: ss => .cons (fun _ ↦ 1/2) (fun _ ↦ by norm_num)
      (by norm_num [Fin.sum_univ_two]) (uniformProduct ss)

theorem uniformProduct_match (ss : Stages) (j : Fin 2) :
    matchProb (uniformProduct ss) j = (1/2 : ℝ)^ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change (1/2 : ℝ) * matchProb (uniformProduct ss) j = (1/2 : ℝ)^(ss.length + 1)
    rw [ih, pow_succ, mul_comm]

/-- The fair independent law attains the exact bound on both inputs. -/
theorem independent_attains (ss : Stages) (hs : AllGuards ss) (j : Fin 2) :
    (uniformProduct ss).average (fun p ↦ expect (branchAt j) (sequenceWP p.programs ⊤)) =
      (1/2 : ℝ) * (1/2 : ℝ)^ss.length := by
  rw [independent_accept (uniformProduct ss) hs, uniformProduct_match]

/-- Boolean test that every guard chosen along a path agrees with j. -/
def pathAgrees : {ss : Stages} → ChoicePath ss → Fin 2 → Bool
  | _, .nil, _ => true
  | _, .cons i tail, j => decide (i = j) && pathAgrees tail j

/-- The actual acceptance of an arbitrary deterministic path is either
the full test trace or zero, depending on all its guard choices. -/
theorem path_accept {ss : Stages} (path : ChoicePath ss) (hs : AllGuards ss) (j : Fin 2) :
    expect (branchAt j) (sequenceWP path.programs ⊤) =
      if pathAgrees path j then 1/2 else 0 := by
  induction path with
  | nil => norm_num [pathAgrees, ChoicePath.programs, sequenceWP, expect_top, branchAt_trace]
  | @cons s ss i tail ih =>
    have h0 : s = guardedStage := hs s (by simp)
    subst s
    have ht : AllGuards ss := fun x hx ↦ hs x (by simp [hx])
    change expect (branchAt j) (wp (guardAction i) (sequenceWP tail.programs ⊤)) = _
    rw [guard_expect, ih ht]
    by_cases h : i = j <;> simp [pathAgrees, h]

/-- A positive-length path cannot pass both input tests: its first guard
already removes one of them. -/
theorem path_sum_upper {ss : Stages} (path : ChoicePath ss) (hs : AllGuards ss)
    (hne : ss ≠ []) :
    expect (branchAt 0) (sequenceWP path.programs ⊤) +
      expect (branchAt 1) (sequenceWP path.programs ⊤) ≤ 1/2 := by
  cases path with
  | nil => exact (hne rfl).elim
  | @cons s ss i tail =>
    have h0 : s = guardedStage := hs s (by simp)
    subst s
    have ht : AllGuards ss := fun x hx ↦ hs x (by simp [hx])
    change expect (branchAt 0) (wp (guardAction i) (sequenceWP tail.programs ⊤)) +
      expect (branchAt 1) (wp (guardAction i) (sequenceWP tail.programs ⊤)) ≤ _
    rw [guard_expect, guard_expect, path_accept tail ht, path_accept tail ht]
    fin_cases i <;> simp <;> split <;> norm_num

variable {κ : Type*} [Fintype κ]

/-- Actual acceptance for one correlated prior on a finite menu of
complete paths; this law is chosen before the input is known. -/
noncomputable def correlatedScore {ss : Stages} (paths : κ → ChoicePath ss)
    (w : κ → ℝ) (j : Fin 2) : ℝ :=
  ∑ i, w i * expect (branchAt j) (sequenceWP (paths i).programs ⊤)

/-- No correlated law on any finite menu of positive-length guard paths
can exceed a quarter on both test inputs. -/
theorem correlated_upper {ss : Stages} (paths : κ → ChoicePath ss) (w : κ → ℝ)
    (hw : w ∈ weights κ) (hs : AllGuards ss) (hne : ss ≠ []) :
    ∃ j, correlatedScore paths w j ≤ 1/4 := by
  have ht : correlatedScore paths w 0 + correlatedScore paths w 1 ≤ 1/2 := by
    unfold correlatedScore
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i, w i * (expect (branchAt 0) (sequenceWP (paths i).programs ⊤) +
          expect (branchAt 1) (sequenceWP (paths i).programs ⊤)) := by
        simp only [mul_add]
      _ ≤ ∑ i, w i * (1/2 : ℝ) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (path_sum_upper (paths i) hs hne) (hw.1 i)
      _ = _ := by rw [← Finset.sum_mul, hw.2]; norm_num
  by_cases h : correlatedScore paths w 0 ≤ 1/4
  · exact ⟨0,h⟩
  · exact ⟨1,by linarith⟩

/-- A path that uses one fixed pre-sampled guard at every stage. -/
def samePath : (ss : Stages) → Fin 2 → ChoicePath ss
  | [], _ => .nil
  | _ :: ss, i => .cons i (samePath ss i)

theorem samePath_agrees (ss : Stages) (i j : Fin 2) :
    pathAgrees (samePath ss i) j = if ss.isEmpty then true else decide (i = j) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    by_cases h : i = j
    · subst j
      have hh : pathAgrees (samePath ss i) i = true := by simpa using ih
      simp [samePath, pathAgrees, hh]
    · simp [samePath, pathAgrees, h]

/-- One pre-sampled fair bit repeated throughout any positive horizon
attains the correlated upper bound on both tests. -/
theorem correlated_attains (ss : Stages) (hs : AllGuards ss) (hne : ss ≠ []) (j : Fin 2) :
    correlatedScore (samePath ss) (fun _ ↦ 1/2) j = 1/4 := by
  have he : ss.isEmpty = false := by cases ss <;> simp_all
  have hp (i : Fin 2) :
      expect (branchAt j) (sequenceWP (samePath ss i).programs ⊤) =
        if i = j then 1/2 else 0 := by
    simp [path_accept _ hs, samePath_agrees, he]
  simp only [correlatedScore, hp]
  fin_cases j <;> norm_num [Fin.sum_univ_two]

/-- The original repetition family really lies in the all-guard class. -/
theorem replicate_allGuards (n : ℕ) : AllGuards (List.replicate n guardedStage) := by
  intro s hs
  exact List.eq_of_mem_replicate hs

/-- Exact independent minimax rate for the arbitrary-length real
repeated-guard program, with matching lower and upper certificates. -/
theorem repeated_independent (n : ℕ) :
    (∀ law : Law (List.replicate n guardedStage),
      ∃ j, law.average (fun p ↦ expect (branchAt j) (sequenceWP p.programs ⊤)) ≤
        (1/2 : ℝ) * (1/2 : ℝ)^n) ∧
    (∃ law : Law (List.replicate n guardedStage),
      ∀ j, law.average (fun p ↦ expect (branchAt j) (sequenceWP p.programs ⊤)) =
        (1/2 : ℝ) * (1/2 : ℝ)^n) := by
  constructor
  · intro law
    simpa only [List.length_replicate] using independent_upper law (replicate_allGuards n)
  · refine ⟨uniformProduct _, fun j ↦ ?_⟩
    simpa only [List.length_replicate] using
      (independent_attains (List.replicate n guardedStage) (replicate_allGuards n) j)

/-- Exact correlated minimax upper bound, for every finite menu of
actual complete paths at every strictly positive horizon. -/
theorem repeated_correlated_upper (n : ℕ) (hn : 0 < n)
    (paths : κ → ChoicePath (List.replicate n guardedStage)) (w : κ → ℝ)
    (hw : w ∈ weights κ) : ∃ j, correlatedScore paths w j ≤ 1/4 :=
  correlated_upper paths w hw (replicate_allGuards n) (by
    cases n with
    | zero => omega
    | succ n => simp)

/-- Exact correlated minimax attainment by two paths and a fair bit. -/
theorem repeated_correlated_attains (n : ℕ) (hn : 0 < n) :
    ∃ paths : Fin 2 → ChoicePath (List.replicate n guardedStage),
      ∃ w : Fin 2 → ℝ, w ∈ weights (Fin 2) ∧ ∀ j, correlatedScore paths w j = 1/4 := by
  refine ⟨samePath _, fun _ ↦ 1/2, ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩,
    fun j ↦ correlated_attains _ (replicate_allGuards n) ?_ j⟩
  cases n with
  | zero => omega
  | succ n => simp

/-- At one stage the fair independent and fair correlated constructions
attain the same quarter score on both input tests. -/
theorem single_stage_equal (j : Fin 2) :
    (uniformProduct [guardedStage]).average
      (fun p ↦ expect (branchAt j) (sequenceWP p.programs ⊤)) = 1/4 ∧
      correlatedScore (samePath [guardedStage]) (fun _ ↦ 1/2) j = 1/4 := by
  have hs : AllGuards [guardedStage] := by simpa using replicate_allGuards 1
  constructor
  · rw [independent_attains [guardedStage] hs j]
    norm_num
  · exact correlated_attains [guardedStage] hs (by simp) j

/-- The empty horizon has no guard and preserves all the test mass, under
any independent law and any correlated law. -/
theorem empty_horizon (law : Law ([] : Stages)) (paths : κ → ChoicePath ([] : Stages))
    (w : κ → ℝ) (hw : w ∈ weights κ) (j : Fin 2) :
    law.average (fun p ↦ expect (branchAt j) (sequenceWP p.programs ⊤)) = 1/2 ∧
      correlatedScore paths w j = 1/2 := by
  have h (i : κ) : expect (branchAt j) (sequenceWP (paths i).programs ⊤) = 1/2 := by
    cases paths i
    norm_num [ChoicePath.programs, sequenceWP, expect_top, branchAt_trace]
  constructor
  · cases law
    norm_num [Law.average, ChoicePath.programs, sequenceWP, expect_top, branchAt_trace]
  · simp only [correlatedScore, h, ← Finset.sum_mul, hw.2, one_mul]

/-- The one-stage rates coincide; at positive n their ratio is exactly
two to the power n−1. This multiplicative identity avoids division by
a variable expression. -/
theorem exponential_factor (n : ℕ) (hn : 0 < n) :
    (2 : ℝ)^(n-1) * ((1/2 : ℝ) * (1/2 : ℝ)^n) = 1/4 := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ]
    calc
      _ = (2 * (1/2 : ℝ))^k * (1/4 : ℝ) := by rw [mul_pow]; ring
      _ = _ := by norm_num

end HorizonPruning.GuardSeparation
