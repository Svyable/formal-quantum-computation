module

public import QuantumComputation.Algorithms.Grover.RankSearch
public import QuantumComputation.Algorithms.Grover.Operators
public import QuantumComputation.Primitives.Hadamard
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Count-aware threshold search

A phase query marks all candidates strictly better than the incumbent.
The iteration count uses the number of marked items. The final candidate check
costs one query. We bound the time to first reach the minimum, assuming fresh
preparation on every retry. This does not supply a test for optimality.
-/
noncomputable section
namespace MultiSearch

/-- Amplitudes multiplied by the square root of the search space size. -/
def amps (q : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | t + 1 =>
    let (a, b) := amps q t
    let m := b - q * (a + b)
    (a + 2 * m, 2 * m - b)

/-- Short Grover runs amplify every target, without a trigonometric approximation. -/
theorem growth {q : ℝ} (hq : 0 ≤ q) (t : ℕ) (ht : 16 * q * (t : ℝ) ^ 2 ≤ 1) :
    (t : ℝ) + 1 ≤ (amps q t).1 ∧ (amps q t).1 ≤ 2 * t + 1 ∧
    1 - 2 * q * t * (t + 1) ≤ (amps q t).2 ∧ (amps q t).2 ≤ 1 := by
  induction t with
  | zero => simp [amps]
  | succ t ih =>
    push_cast at ht
    have ht0 : (0 : ℝ) ≤ t := by positivity
    have hqt := mul_nonneg hq ht0
    obtain ⟨ha,hA,hb,hB⟩ := ih (by nlinarith)
    have ha0 : 0 ≤ (amps q t).1 := by linarith
    have hb0 : 0 ≤ (amps q t).2 := by linarith
    have hlow := mul_nonneg hq (add_nonneg ha0 hb0)
    have hu := mul_le_mul_of_nonneg_left (add_le_add hA hB) hq
    rw [amps]
    push_cast
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith

/-- Number of phase queries for a short run at inverse amplitude r. -/
def rounds (r : ℝ) := ⌊r / 4⌋₊

theorem bounds {q r : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 1 ≤ r)
    (he : q * r ^ 2 = 1) :
    let t := rounds r
    1 / 16 ≤ q * (amps q t).1 ^ 2 ∧ q * (amps q t).1 ^ 2 ≤ 1 ∧
    (t : ℝ) + 1 ≤ q * (amps q t).1 ^ 2 * (20 * r) := by
  intro t
  have hlo : (t : ℝ) ≤ r / 4 := Nat.floor_le (by linarith)
  have hhi : r / 4 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : 16 * q * (t : ℝ) ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ t) hlo 2) hq
    linarith
  obtain ⟨ha,hA,_,_⟩ := growth hq t ht
  have hl : 1 / 16 ≤ q * (amps q t).1 ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0 ≤ r / 4) (hhi.le.trans ha) 2) hq
    linarith
  refine ⟨hl, ?_, ?_⟩
  · by_cases hz : t = 0
    · rw [hz]
      simpa [amps] using hq1
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
      (show (amps q t).1 ≤ r by linarith) 2) hq).trans he.le
  · nlinarith [mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ r)]
end MultiSearch

end

noncomputable section
namespace MultiSearch
open scoped Matrix
open Finset
variable {D : ℕ} [NeZero D]

omit [NeZero D] in
/-- Simultaneous phase flip on the marked computational basis indices. -/
def mark (S : Finset (Fin D)) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨Matrix.diagonal (fun i => if i ∈ S then -1 else 1), by
    rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
    intro i
    split <;> simp [Unitary.mem_iff]⟩

/-- Reflection about the uniform vector, written for an arbitrary dimension. -/
def diff (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  (Matrix.of fun _ _ => 2 / (D : ℂ)) - 1

/-- State after t Grover iterations from a uniform superposition. -/
def state (S : Finset (Fin D)) (t : ℕ) : Fin D → ℂ :=
  ((diff D * (mark S).val) ^ t) *ᵥ (fun _ => 1 / (Real.sqrt D : ℂ))

omit [NeZero D] in
lemma step (S : Finset (Fin D)) (v : Fin D → ℂ) (i : Fin D) :
    ((diff D * (mark S).val) *ᵥ v) i =
      2 / (D : ℂ) * ∑ j, (if j ∈ S then -v j else v j) -
      (if i ∈ S then -v i else v i) := by
  have hm : (mark S).val *ᵥ v = fun j => if j ∈ S then -v j else v j := by
    funext j
    simp [mark, Matrix.mulVec, dotProduct, Matrix.diagonal, ite_mul]
  rw [← Matrix.mulVec_mulVec, hm, diff, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Matrix.mulVec_eq_sum]
  simp [-op_smul_eq_smul, Finset.mul_sum]

omit [NeZero D] in
lemma phaseSum (S : Finset (Fin D)) (a b : ℝ) :
    (∑ j : Fin D, if j ∈ S then -((a : ℂ) / (Real.sqrt D : ℂ))
      else (b : ℂ) / (Real.sqrt D : ℂ)) =
    (D : ℂ) * (b / (Real.sqrt D : ℂ)) -
      S.card * (((a : ℂ) + b) / (Real.sqrt D : ℂ)) := by
  let f := fun j : Fin D => if j ∈ S then -((a : ℂ) / (Real.sqrt D : ℂ))
    else (b : ℂ) / (Real.sqrt D : ℂ)
  rw [← sum_add_sum_compl S f]
  rw [sum_congr rfl (show ∀ i ∈ S, f i = -((a : ℂ) / (Real.sqrt D : ℂ))
      from fun i hi => ite_eq_left hi),
    sum_congr rfl (show ∀ i ∈ Sᶜ, f i = (b : ℂ) / (Real.sqrt D : ℂ)
      from fun i hi => ite_eq_right (mem_compl.mp hi))]
  simp only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin]
  rw [Nat.cast_sub (by simpa using S.card_le_univ)]
  ring

theorem amplitudes (S : Finset (Fin D)) (t : ℕ) (i : Fin D) :
    state S t i = (↑(if i ∈ S then (amps (S.card / (D : ℝ)) t).1
      else (amps (S.card / (D : ℝ)) t).2) : ℂ) / (Real.sqrt D : ℂ) := by
  induction t generalizing i with
  | zero => simp [state, amps]
  | succ t ih =>
    have e : state S (t + 1) = (diff D * (mark S).val) *ᵥ state S t := by
      rw [state, pow_succ', ← Matrix.mulVec_mulVec]; rfl
    rw [e, step]
    simp_rw [ih]
    simp_rw [show ∀ j : Fin D, ∀ a b : ℝ,
      (if j ∈ S then -((↑(if j ∈ S then a else b) : ℂ) / (Real.sqrt D : ℂ))
        else (↑(if j ∈ S then a else b) : ℂ) / (Real.sqrt D : ℂ)) =
      (if j ∈ S then -((a : ℂ) / (Real.sqrt D : ℂ)) else (b : ℂ) / (Real.sqrt D : ℂ))
      from fun j a b => by by_cases hj : j ∈ S <;> simp [hj]]
    rw [phaseSum, amps]
    have hd : (D : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
    by_cases hi : i ∈ S <;> simp [hi] <;> field_simp
    ring

/-- Born probability of a single basis index after t iterations. -/
def mass (S : Finset (Fin D)) (t : ℕ) (i : Fin D) : ℝ :=
  Complex.normSq (state S t i)

/-- Total probability of measuring an index in the marked set. -/
def success (S : Finset (Fin D)) (t : ℕ) := ∑ i ∈ S, mass S t i

lemma targetMass (S : Finset (Fin D)) (t : ℕ) {i : Fin D} (hi : i ∈ S) :
    mass S t i = (amps (S.card / (D : ℝ)) t).1 ^ 2 / D := by
  rw [mass, amplitudes, ite_eq_left hi, map_div₀, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), sq]

lemma total (S : Finset (Fin D)) (t : ℕ) :
    success S t = S.card / (D : ℝ) * (amps (S.card / (D : ℝ)) t).1 ^ 2 := by
  unfold success
  rw [sum_congr rfl (fun i hi => targetMass S t hi), sum_const, nsmul_eq_mul]
  ring

theorem uniform (S : Finset (Fin D)) (t : ℕ) {i : Fin D} (hi : i ∈ S)
    (hp : 0 < success S t) :
    mass S t i / success S t = 1 / (S.card : ℝ) := by
  have h : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ⟨i, hi⟩
  rw [div_eq_div_iff hp.ne' h.ne', targetMass S t hi, total]
  ring

/-- Short schedule for a known number j of marked indices in dimension D. -/
def lengthFor (D j : ℕ) := rounds (Real.sqrt D / Real.sqrt j)

theorem trial (S : Finset (Fin D)) (hj : 0 < S.card) :
    let t := lengthFor D S.card
    1 / 16 ≤ success S t ∧ success S t ≤ 1 ∧
      (t : ℝ) + 1 ≤ success S t * (20 * Real.sqrt D / Real.sqrt S.card) := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hc : (S.card : ℝ) ≤ D := by exact_mod_cast (by simpa using S.card_le_univ : S.card ≤ D)
  have hj' : (0 : ℝ) < S.card := by exact_mod_cast hj
  have he : (S.card / (D : ℝ)) * (Real.sqrt D / Real.sqrt S.card) ^ 2 = 1 := by
    rw [div_pow, Real.sq_sqrt hD.le, Real.sq_sqrt hj'.le]
    field_simp
  intro t
  rw [total, mul_div_assoc]
  exact bounds (by positivity) ((div_le_one hD).mpr hc)
    ((one_le_div (by positivity)).mpr (Real.sqrt_le_sqrt hc)) he

/-- Query cost including one final candidate check. -/
def calls (D j : ℕ) : ℝ := (lengthFor D j : ℝ) + 1

/-- Success probability of the known-count schedule at rank j. -/
def chance (S : ℕ → Finset (Fin D)) (j : ℕ) := success (S j) (lengthFor D j)

theorem budget {n : ℕ} (hd : D = n + 1) (S : ℕ → Finset (Fin D))
    (hs : ∀ k < n, (S (k + 1)).card = k + 1) :
    RankCost.AttemptBudget (chance S) (calls D) (20 * Real.sqrt (n + 1 : ℝ)) n where
  nonneg k _ := by unfold calls; positivity
  prob k hk := by
    have h := trial (S (k + 1)) (by rw [hs k hk]; omega)
    dsimp only at h
    rw [hs k hk] at h
    exact ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 16) h.1, h.2.1⟩
  budget k hk := by
    have h := (trial (S (k + 1)) (by rw [hs k hk]; omega)).2.2
    rw [hs k hk] at h
    have hd' : (D : ℝ) = n + 1 := by exact_mod_cast hd
    rw [hd', Nat.cast_add, Nat.cast_one] at h
    exact h

/-- Known-count schedule. The starting rank is uniform among D = n + 1 ranks. -/
theorem expected {n : ℕ} (hd : D = n + 1) (S : ℕ → Finset (Fin D))
    (hs : ∀ k < n, (S (k + 1)).card = k + 1) :
    let costs := Set.range (fun t : ℕ =>
      (∑ i ∈ range (n + 1), RankCost.truncated (chance S) (calls D) (t + 1) i) / (n + 1 : ℝ))
    BddAbove costs ∧ sSup costs ≤ 40 * (Real.sqrt D - 1) := by
  have hd' : (D : ℝ) = n + 1 := by exact_mod_cast hd
  rw [hd', show (40 : ℝ) = 2 * 20 by norm_num]
  exact RankCost.unboundedSearch (by norm_num) (budget hd S hs)
end MultiSearch

end

noncomputable section
namespace MultiSearch
open Finset
open scoped Matrix
variable {m : ℕ}
local notation "d" => 2 ^ m

/-- The first column prepares the search state, then applies t phase queries and diffusions. -/
def circuit (S : Finset (Fin d)) (t : ℕ) : Operator.Unitary d :=
  (Grover.diffuserUnitary * mark S) ^ t * hadamardUnitary

lemma column (S : Finset (Fin d)) (t : ℕ) (i : Fin d) :
    (circuit S t).val i 0 = state S t i := by
  have he : (Grover.diffuserUnitary (n := m)).val = diff d := by
    change Grover.diffuserMatrix = _
    simp [Grover.diffuserMatrix, diff]
  change ((((Grover.diffuserUnitary (n := m)).val * (mark S).val) ^ t) * hadamardMatrix m) i 0 = _
  rw [he]
  rw [Matrix.mul_apply, state, Matrix.mulVec, dotProduct]
  simp only [hadamardMatrix_apply_zero, Nat.cast_pow, Nat.cast_ofNat]

/-- Measurement probability obtained from the circuit on the zero input. -/
def born (S : Finset (Fin d)) (t : ℕ) (i : Fin d) :=
  Complex.normSq ((circuit S t).val i 0)

theorem normalized (S : Finset (Fin d)) (t : ℕ) : ∑ i, born S t i = 1 := by
  have e := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M 0 0)
    (Matrix.UnitaryGroup.star_mul_self (circuit S t))
  apply Complex.ofReal_injective
  simp only [born, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.ofReal_one]
  simpa [Matrix.mul_apply, Matrix.star_apply] using e

/-- Threshold oracle for an arbitrary strict total ranking. -/
def better (rank : Fin d ≃ Fin d) (j : ℕ) : Finset (Fin d) :=
  univ.filter fun i => (rank i).val < j

lemma reindex (rank : Fin d ≃ Fin d) {j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ better rank j, f (rank i).val = ∑ r ∈ range j, f r := by
  refine sum_bij (fun i _ => (rank i).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simpa [better] using hi
  · exact fun i _ l _ he => rank.injective (Fin.ext he)
  · intro b hb
    have h := mem_range.mp hb
    refine ⟨rank.symm ⟨b, h.trans_le hj⟩, ?_, ?_⟩ <;> simp [better, h]

lemma size (rank : Fin d ≃ Fin d) {j : ℕ} (hj : j ≤ d) :
    (better rank j).card = j := by
  have h := reindex rank hj (fun _ => 1)
  simpa using h

theorem selected (S : Finset (Fin d)) {i : Fin d} (hi : i ∈ S) :
    let t := lengthFor d S.card
    born S t i / (∑ x ∈ S, born S t x) = 1 / (S.card : ℝ) := by
  simp only [born, column]
  exact uniform S _ hi (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 16)
    (trial S (card_pos.mpr ⟨i, hi⟩)).1)

/-- Expected continuation after measuring the search register and verifying the candidate.
An unmarked outcome leaves the incumbent unchanged. -/
def after (rank : Fin d ≃ Fin d) (j : ℕ) (f : ℕ → ℝ) :=
  let S := better rank j
  ∑ i, born S (lengthFor d j) i * f (if i ∈ S then (rank i).val else j)

theorem after_eq (rank : Fin d ≃ Fin d) {j : ℕ} (hj : j ≤ d) (hp : 0 < j) (f : ℕ → ℝ) :
    after rank j f = (1 - chance (better rank) j) * f j +
      chance (better rank) j * ((∑ r ∈ range j, f r) / j) := by
  let S := better rank j
  let t := lengthFor d j
  have hc : S.card = j := size rank hj
  have hsum : ∑ i ∈ S, born S t i = chance (better rank) j := by
    simp only [born, column, chance, success, mass, S, t]
  have hmiss : ∑ i ∈ Sᶜ, born S t i = 1 - chance (better rank) j := by
    have hh := sum_add_sum_compl S (born S t)
    rw [normalized, hsum] at hh
    linarith
  have heq (i : Fin d) (hi : i ∈ S) : born S t i = chance (better rank) j / j := by
    have hpos : 0 < success S t := by
      have h := (trial S (by omega)).1
      rw [hc] at h
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 16) h
    rw [born, column]
    change mass S t i = success S t / j
    have h := uniform S t hi hpos
    rw [hc, div_eq_iff hpos.ne'] at h
    rw [h]; ring
  unfold after
  dsimp only
  rw [← sum_add_sum_compl S]
  rw [add_comm, ← hmiss, sum_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by
      rw [ite_eq_right (show i ∉ better rank j from mem_compl.mp hi)]
  · rw [← reindex rank hj f, ← mul_div_assoc]
    rw [mul_div_right_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [ite_eq_left hi, heq i hi]

/-- Finite-horizon expected number of oracle calls evaluated from the circuit outcomes. -/
def queries (rank : Fin d ≃ Fin d) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | t + 1, k + 1 => calls d (k + 1) + after rank (k + 1) (queries rank t)

theorem recurrence (rank : Fin d ≃ Fin d) (t : ℕ) :
    ∀ j < d, queries rank t j = RankCost.truncated (chance (better rank)) (calls d) t j := by
  induction t with
  | zero => intro j _; rfl
  | succ t ih =>
    rintro (_ | k) hk
    · rfl
    rw [queries, after_eq rank hk.le (by omega), RankCost.truncated, ih _ hk,
      sum_congr rfl (show ∀ i ∈ range (k + 1), queries rank t i =
        RankCost.truncated (chance (better rank)) (calls d) t i from
        fun i hi => ih i ((mem_range.mp hi).trans hk))]
    push_cast; ring

/-- Expected queries to first reach rank zero for the count-aware schedule.
The initial incumbent is uniform. This is a hitting cost, not a stopping test. -/
theorem circuitCost (rank : Fin d ≃ Fin d) :
    let costs := Set.range fun t : ℕ => (∑ j ∈ range d, queries rank (t + 1) j) / (d : ℕ)
    BddAbove costs ∧ sSup costs ≤ 40 * (Real.sqrt (d : ℕ) - 1) := by
  have hd : (d : ℕ) = (d : ℕ) - 1 + 1 := by have := Nat.one_le_two_pow (n := m); omega
  have h := expected hd (better rank) (fun k hk => size rank (by omega))
  have he (t : ℕ) : (∑ j ∈ range d, queries rank (t + 1) j) / (d : ℕ) =
      (∑ j ∈ range ((d : ℕ) - 1 + 1),
        RankCost.truncated (chance (better rank)) (calls d) (t + 1) j) /
        (↑((d : ℕ) - 1) + 1 : ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← hd]
    exact congrArg (· / ((d : ℕ) : ℝ)) (sum_congr rfl fun j hj =>
      recurrence rank (t + 1) j (mem_range.mp hj))
  simp_rw [he]
  exact h

end MultiSearch

end
