module

public import QuantumComputation.Algorithms.Grover.Controller

/-!
# Finite-budget minimum finding

Reserve eight times the window before starting a block. Return the incumbent
if the next block does not fit. Success resets the window and failure doubles it.
The minimum is never tested by the stopping rule. The error bound compares
this finite program with the expected charge until first hitting rank zero.
-/

@[expose] public section

noncomputable section
namespace MultiSearch.Control
open Finset
variable {m b : ℕ} {z : Fin (2 ^ m)}
local notation "d" => 2 ^ m

/-- Error after measuring a trial and verifying membership. -/
def risk (S : Finset (Fin d)) (t : ℕ) (Y : Fin d → Pack z b) (N : Pack z b) : ℝ :=
  ∑ i, born S t i * (if i ∈ S then (Y i).err else N.err)

lemma attempt_err (S : Finset (Fin d)) (M : ℕ) (hM : 0 < M)
    (Y : Fin d → Pack z b) (N : Pack z b) :
    (attempt S M hM Y N).err =
      (risk S 0 Y N + (∑ t ∈ range M, risk S t Y N) / M) / 2 := by
  unfold attempt
  dsimp only
  rw [show ∀ {c e : ℕ} (P : Pack z c) (h : c ≤ e), (widen P h).err = P.err from
    fun _ _ => rfl, coin_err, ← Fin.sum_univ_eq_sum_range]
  rfl

lemma risk_bound (rank : Fin d ≃ Fin d) (j t : ℕ) (Y : Fin d → Pack z b) (N : Pack z b)
    (B a g : ℝ) (f : ℕ → ℝ)
    (hy : ∀ i, B * (Y i).err ≤ a + f (rank i).val)
    (hn : B * N.err ≤ a + g) :
    let S := better rank j
    B * risk S t Y N ≤ a + (∑ i ∈ S, born S t i * f (rank i).val) +
      (1 - success S t) * g := by
  intro S
  let w := born S t
  have hw (i) : 0 ≤ w i := Complex.normSq_nonneg _
  have hsum : (∑ i ∈ Sᶜ, w i) = 1 - success S t := by
    have h := sum_add_sum_compl S w
    have hs : ∑ i ∈ S, w i = success S t := by simp only [w, born, column, success, mass]
    rw [hs, show ∑ i, w i = 1 from normalized S t] at h
    linarith
  unfold risk
  rw [← hsum, ← sum_add_sum_compl S, mul_add, sum_mul]
  have h1 : (∑ i ∈ S, w i * a) + (∑ i ∈ Sᶜ, w i * a) = a := by
    rw [sum_add_sum_compl, ← sum_mul, show ∑ i, w i = 1 from normalized S t, one_mul]
  calc
    _ ≤ (∑ i ∈ S, (w i * a + w i * f (rank i).val)) +
        (∑ i ∈ Sᶜ, (w i * a + w i * g)) := by
      rw [mul_sum, mul_sum]
      apply add_le_add
      · refine sum_le_sum fun i hi => ?_
        rw [ite_eq_left hi, mul_left_comm, ← mul_add]
        exact mul_le_mul_of_nonneg_left (hy i) (hw i)
      · refine sum_le_sum fun i hi => ?_
        rw [ite_eq_right (mem_compl.mp hi), mul_left_comm, ← mul_add]
        exact mul_le_mul_of_nonneg_left hn (hw i)
    _ = _ := by rw [sum_add_distrib, sum_add_distrib]; unfold w at *; linarith

lemma attempt_bound (rank : Fin d ≃ Fin d) (j M : ℕ) (hm : 0 < M)
    (Y : Fin d → Pack z b) (N : Pack z b) (B a g : ℝ) (f : ℕ → ℝ)
    (hy : ∀ i, B * (Y i).err ≤ a + f (rank i).val)
    (hn : B * N.err ≤ a + g) :
    let S := better rank j
    B * (attempt S M hm Y N).err ≤ a + gain rank j M f + (1 - mix S M) * g := by
  intro S
  let G := fun t => ∑ i ∈ S, born S t i * f (rank i).val
  have h (t : ℕ) : B * risk S t Y N ≤ a + G t + (1 - success S t) * g :=
    risk_bound rank j t Y N B a g f hy hn
  have hs := sum_le_sum (s := range M) (fun t _ => h t)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, sum_sub_distrib] at hs
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hs
  rw [attempt_err]
  change _ ≤ a + (G 0 + (∑ t ∈ range M, G t) / M) / 2 +
    (1 - (success S 0 + (∑ t ∈ range M, success S t) / M) / 2) * g
  have hp : (0 : ℝ) < M := by positivity
  field_simp
  linarith [mul_le_mul_of_nonneg_left (h 0) hp.le]

/-- Retry until the first improvement or exhaustion of the block. -/
def block (S : Finset (Fin d)) (M : ℕ) (hm : 0 < M)
    (Y : Fin d → Pack z b) (N : Pack z b) : (l : ℕ) → Pack z (l * (6 * M) + b)
  | 0 => widen N (by simp)
  | l + 1 => widen (attempt S M hm
      (fun i => widen (Y i) (show b ≤ l * (6 * M) + b by omega)) (block S M hm Y N l))
      (by exact le_of_eq (by ring))

lemma block_bound (rank : Fin d ≃ Fin d) (j M : ℕ) (hm : 0 < M)
    (Y : Fin d → Pack z b) (N : Pack z b) (B a g : ℝ) (f : ℕ → ℝ)
    (hy : ∀ i, B * (Y i).err ≤ a + f (rank i).val)
    (hn : B * N.err ≤ a + g) (l : ℕ) :
    let S := better rank j
    B * (block S M hm Y N l).err ≤ a +
      firstGain (mix S M) (gain rank j M f) l + (1 - mix S M) ^ l * g := by
  intro S
  induction l with
  | zero => simpa [block, widen, firstGain] using hn
  | succ l ih =>
    let W := fun i => widen (Y i) (show b ≤ l * (6 * M) + b by omega)
    have h := attempt_bound rank j M hm W (block S M hm Y N l) B a
      (firstGain (mix S M) (gain rank j M f) l + (1 - mix S M) ^ l * g) f hy
      (by rw [← add_assoc]; exact ih)
    rw [block, firstGain, pow_succ]
    exact h.trans_eq (by dsimp only [S]; ring)

/-- Index of the least element, used only in the specification. -/
def optimum (rank : Fin d ≃ Fin d) := rank.symm 0

/-- Unroll at most t blocks with remaining budget r and window M. -/
def loop (rank : Fin d ≃ Fin d) :
    (t r M : ℕ) → 0 < M → Fin d → Pack (optimum rank) (6 * r + 1)
  | 0, _, _, _, i => widen (finish _ i) (by omega)
  | t + 1, r, M, hm, i =>
    if h : 8 * M ≤ r then
      widen (block (better rank (rank i).val) M hm
        (loop rank t (r - 8 * M) 1 (by decide))
        (loop rank t (r - 8 * M) (2 * M) (by omega) i) 8) (by omega)
    else widen (finish _ i) (by omega)

lemma zero_gain (rank : Fin d ≃ Fin d) (M l : ℕ) (f : ℕ → ℝ) :
    firstGain (mix (better rank 0) M) (gain rank 0 M f) l = 0 := by
  have hg : gain rank 0 M f = 0 := by simp [gain, better]
  rw [hg]
  induction l with
  | zero => rfl
  | succ l ih => rw [firstGain, ih]; ring

/-- Budget already reserved on paths that have not yet hit the minimum. -/
def slack (B r j : ℕ) : ℝ := if j = 0 then 0 else (B : ℝ) - r

lemma slack_le {B r : ℕ} (h : r ≤ B) (j : ℕ) :
    slack B r j ≤ (B : ℝ) - r := by
  unfold slack
  split
  · exact sub_nonneg.mpr (by exact_mod_cast h)
  · exact le_rfl

lemma charge_pos (rank : Fin d ≃ Fin d) (t : ℕ) :
    ∀ M j : ℕ, 0 < M → (if t = 0 ∨ j = 0 then 0 else 8 * (M : ℝ)) ≤ charge rank t M j := by
  induction t with
  | zero => simp [charge]
  | succ t ih =>
    have h (M j : ℕ) (hm : 0 < M) : 0 ≤ charge rank t M j :=
      le_trans (b := if t = 0 ∨ j = 0 then 0 else 8 * (M : ℝ)) (by split <;> positivity) (ih M j hm)
    rintro M (_ | k) hm
    · simp [charge]
    have hg : 0 ≤ gain rank (k + 1) M (charge rank t 1) := by
      have hs (u : ℕ) : 0 ≤ ∑ i ∈ better rank (k + 1),
          born (better rank (k + 1)) u i * charge rank t 1 (rank i).val :=
        sum_nonneg fun i _ => mul_nonneg (Complex.normSq_nonneg _) (h _ _ (by decide))
      unfold gain
      exact div_nonneg (add_nonneg (hs 0) (div_nonneg (sum_nonneg fun i _ => hs i)
        (by positivity))) (by norm_num)
    have hf (l : ℕ) : 0 ≤ firstGain (mix (better rank (k + 1)) M)
        (gain rank (k + 1) M (charge rank t 1)) l := by
      induction l with
      | zero => exact le_rfl
      | succ l hl =>
        rw [firstGain]
        exact add_nonneg hg (mul_nonneg (sub_nonneg.mpr (mix_range _ M hm).2) hl)
    simp only [Nat.succ_ne_zero, or_self, ite_false, charge]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (hf 8))
      (mul_nonneg (by unfold miss; positivity) (h _ _ (by omega)))

lemma stop_bound (rank : Fin d ≃ Fin d) (B r M t : ℕ) (hm : 0 < M) (i : Fin d)
    (hs : r = 0 ∨ (0 < t ∧ r < 8 * M)) :
    B * (finish (optimum rank) i).err ≤
      slack B r (rank i).val + charge rank t M (rank i).val := by
  have hz : (rank i).val = 0 ↔ i = optimum rank := by
    rw [optimum, ← Equiv.apply_eq_iff_eq rank, Equiv.apply_symm_apply]
    exact ⟨fun e => Fin.ext e, fun e => by rw [e]; rfl⟩
  have hc := charge_pos rank t M (rank i).val hm
  by_cases h : (rank i).val = 0
  · simp [h] at hc
    simpa [finish, slack, hz.mp h, h, optimum] using hc
  · simp only [finish, ite_eq_right (mt hz.mpr h), mul_one, slack, ite_eq_right h]
    rcases hs with rfl | ⟨ht, hr⟩
    · split at hc <;> push_cast <;> linarith
    · rw [ite_eq_right (not_or.mpr ⟨ht.ne', h⟩)] at hc
      have hr' : (r : ℝ) < 8 * M := by exact_mod_cast hr
      linarith

lemma loop_bound (rank : Fin d ≃ Fin d) (B t : ℕ) :
    ∀ r M (hm : 0 < M) (i : Fin d), r ≤ B → r ≤ t →
    B * (loop rank t r M hm i).err ≤
      slack B r (rank i).val + charge rank t M (rank i).val := by
  induction t with
  | zero =>
    intro r M hm i _ hr
    exact stop_bound rank B r M 0 hm i (.inl (by omega))
  | succ t ih =>
    intro r M hm i hr ht
    rw [loop]
    split
    next h =>
      let Y := loop rank t (r - 8 * M) 1 (by decide)
      let N := loop rank t (r - 8 * M) (2 * M) (by omega) i
      let a := (B : ℝ) - ↑(r - 8 * M)
      have hy (x : Fin d) : B * (Y x).err ≤ a + charge rank t 1 (rank x).val :=
        (ih _ 1 (by decide) x (by omega) (by omega)).trans
          (add_le_add_left (slack_le (by omega) _) _)
      have hn : B * N.err ≤ slack B (r - 8 * M) (rank i).val +
          charge rank t (2 * M) (rank i).val := ih _ _ _ i (by omega) (by omega)
      change B * (block (better rank (rank i).val) M hm Y N 8).err ≤ _
      cases e : (rank i).val with
      | zero =>
        rw [e, slack, ite_eq_left rfl] at hn
        have hy' (x : Fin d) : B * (Y x).err ≤ 0 + (a + charge rank t 1 (rank x).val) := by
          simpa using hy x
        have hh := block_bound rank 0 M hm Y N B 0 (charge rank t (2 * M) 0)
          (fun j => a + charge rank t 1 j) hy' hn 8
        cases t <;> simpa [zero_gain, slack, charge] using hh
      | succ k =>
        rw [e, slack, ite_eq_right (Nat.succ_ne_zero k)] at hn
        have hh := block_bound rank (k + 1) M hm Y N B a (charge rank t (2 * M) (k + 1))
          (charge rank t 1) hy hn 8
        apply hh.trans
        rw [slack, ite_eq_right (Nat.succ_ne_zero k), charge]
        unfold a miss
        rw [Nat.cast_sub h]
        push_cast
        exact le_of_eq (by ring)
    next h =>
      exact stop_bound rank B r M (t + 1) hm i (.inr ⟨by omega, by omega⟩)

open ResourceCounting QProg Operator
open scoped NNReal ENNReal

/-- Start with a uniform incumbent and reserve B trial queries. -/
def search (rank : Fin d ≃ Fin d) (B : ℕ) : Pack (optimum rank) (1 + (6 * B + 1)) :=
  choose (by positivity : 0 < (d : ℕ)) (loop rank B B 1 (by decide))

theorem error_budget (rank : Fin d ≃ Fin d) (B : ℕ) :
    B * (search rank B).err ≤ 160 * (Real.sqrt (d : ℕ) - 1) := by
  obtain ⟨hb, hu⟩ := blindCost rank
  have hc := (le_csSup hb (Set.mem_range_self B)).trans hu
  have he : ∑ i : Fin d, charge rank B 1 (rank i).val =
      ∑ j ∈ range d, charge rank B 1 j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Equiv.sum_comp rank (fun i => charge rank B 1 i.val)
  apply le_trans _ hc
  change (B : ℝ) * ((∑ i, (loop rank B B 1 (by decide) i).err) / ((d : ℕ) : ℝ)) ≤ _
  rw [← mul_div_assoc, mul_sum, ← he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun i _ => ?_
  simpa [slack] using loop_bound rank B B B 1 (by decide) i le_rfl le_rfl

/-- Sufficient trial budget for error at most one third. -/
def limit (m : ℕ) := ⌈480 * Real.sqrt ((2 ^ m : ℕ) : ℝ)⌉₊

theorem failure_le (rank : Fin d ≃ Fin d) :
    (search rank (limit m)).err ≤ 1 / 3 := by
  have hl : 480 * Real.sqrt (d : ℕ) ≤ (limit m : ℝ) := Nat.le_ceil _
  have hp : (0 : ℝ) < Real.sqrt (d : ℕ) := by positivity
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < limit m by linarith)
  linarith [error_budget rank (limit m)]

/-- Finite minimum search with a fixed dimension-dependent budget. -/
def program (rank : Fin d ≃ Fin d) := (search rank (limit m)).code

theorem failure_exact (rank : Fin d ≃ Fin d) (B : ℕ) (Δ : CQState (Store Unit) d) :
    expect ((interp (search rank B).code).toStateFun Δ) (bad (optimum rank)) =
      (search rank B).err * Δ.trace := by
  rw [← expect_wp]
  have he : ∀ σ, (wp (search rank B).code (bad (optimum rank)) σ).1 =
      (search rank B).err • ((⊤ : CQAssertion (Store Unit) d) σ).1 := by
    intro σ
    ext1
    have h := (search rank B).spec σ
    unfold value at h
    rw [h]
    simp
  rw [expect_eq_mul_of_apply_eq_smul Δ _ he, expect_top]

/-- The error guarantee holds simultaneously for every finite trial budget. -/
theorem anytime (rank : Fin d ≃ Fin d) (B : ℕ) (Δ : CQState (Store Unit) d) :
    B * expect ((interp (search rank B).code).toStateFun Δ) (bad (optimum rank)) ≤
      160 * (Real.sqrt (d : ℕ) - 1) * Δ.trace := by
  rw [failure_exact, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (error_budget rank B) (by positivity)

theorem failure_probability (rank : Fin d ≃ Fin d) (Δ : CQState (Store Unit) d) :
    expect ((interp (program rank)).toStateFun Δ) (bad (optimum rank)) ≤
      (1 / 3 : ℝ) * Δ.trace := by
  rw [program, failure_exact]
  exact mul_le_mul_of_nonneg_right (failure_le rank) (by positivity)

/-- An upper bound on the mean number of primitive operations. -/
def costLimit (n : ℕ) : ℝ≥0 := ⟨2888 * Real.sqrt (2 ^ n : ℕ), by positivity⟩

theorem cost_sqrt (rank : Fin d ≃ Fin d) :
    CostBound (model d) (program rank) (costLimit m) := by
  apply (search rank (limit m)).cost.mono
  change ((↑(1 + (6 * limit m + 1)) : ℝ≥0) : ℝ) ≤ 2888 * Real.sqrt (d : ℕ)
  push_cast
  have h : (limit m : ℝ) < 480 * Real.sqrt (d : ℕ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hd : (1 : ℝ) ≤ Real.sqrt (d : ℕ) := Real.one_le_sqrt.mpr
    (by exact_mod_cast (Nat.one_le_two_pow (n := m)))
  push_cast at h hd
  linarith

theorem expected_cost (rank : Fin d ≃ Fin d) (Δ : CQState (Store Unit) d) :
    expectedCost (model d) (program rank) Δ ≤
      (Δ.trace : ℝ≥0∞) * ↑(costLimit m) :=
  (cost_sqrt rank).expectedCost_le Δ

/-- The final register holds the specified index. -/
def correct (a : Fin d) : CQAssertion (Store Unit) d :=
  fun σ => Operator.Observable.ofProp (σ () = (a.val : ℤ))

theorem termination (rank : Fin d ≃ Fin d) : QProg.Lossless (program rank) :=
  (search rank (limit m)).loss

theorem partition (a : Fin d) (Δ : CQState (Store Unit) d) :
    expect Δ (bad a) + expect Δ (correct a) = Δ.trace := by
  have he (σ : Store Unit) : (bad a σ).1 + (correct a σ).1 = 1 := by
    by_cases h : σ () = (a.val : ℤ) <;> simp [bad, correct, Operator.Observable.ofProp, h]
  rw [← expect_assertion_add Δ _ _ (fun σ => (he σ).le)]
  have ht : (bad a).add (correct a) (fun σ => (he σ).le) = ⊤ := by
    funext σ
    exact Subtype.ext (he σ)
  rw [ht, expect_top]

theorem success_probability (rank : Fin d ≃ Fin d) (Δ : CQState (Store Unit) d) :
    (2 / 3 : ℝ) * Δ.trace ≤
      expect ((interp (program rank)).toStateFun Δ) (correct (optimum rank)) := by
  have h := partition (optimum rank) ((interp (program rank)).toStateFun Δ)
  rw [(termination rank).trace_eq] at h
  linarith [failure_probability rank Δ]

/-- Count all possible threshold phases and the verification assignments.
This conservatively includes the final write and any coincident unitaries. -/
def queries (n : ℕ) : CostModel (2 ^ n) where
  assignmentCost := 1
  measurementCost := fun _ => 0
  resetCost := 0
  unitaryCost := by
    classical
    exact fun U => if ∃ S : Finset (Fin (2 ^ n)), U = mark S then 1 else 0

@[simp] theorem queries_mark (S : Finset (Fin d)) : (queries m).unitaryCost (mark S) = 1 := by
  simp [queries, show ∃ T : Finset (Fin d), mark S = mark T from ⟨S, rfl⟩]

lemma queries_le (c : Code d) (Δ : CQState (Store Unit) d) :
    expectedCost (queries m) c Δ ≤ expectedCost (model d) c Δ := by
  induction c generalizing Δ with
  | skip | abort | assign => exact le_rfl
  | qMeasure | qSet => simp [expectedCost, queries, model]
  | qAssign U =>
    simp only [expectedCost, queries, model]
    split
    · exact le_rfl
    · simp
  | qSeq _ _ ih₁ ih₂ | qIf _ _ _ ih₁ ih₂ =>
    simp only [expectedCost]
    exact add_le_add (ih₁ _) (ih₂ _)
  | qWhile guard body ih =>
    simp only [expectedCost]
    apply iSup_mono
    intro n
    induction n generalizing Δ with
    | zero => exact le_rfl
    | succ n hn =>
      rw [whileRecCost_succ, whileRecCost_succ]
      exact add_le_add (ih _) (hn _)

theorem expected_queries (rank : Fin d ≃ Fin d) (Δ : CQState (Store Unit) d) :
    expectedCost (queries m) (program rank) Δ ≤
      (Δ.trace : ℝ≥0∞) * ↑(costLimit m) :=
  (queries_le _ _).trans (expected_cost rank Δ)

end MultiSearch.Control
end
