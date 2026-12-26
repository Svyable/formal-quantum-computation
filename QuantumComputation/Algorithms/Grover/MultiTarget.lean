/-
Copyright 2026 Sven Hardy Benson.
Licensed under Apache-2.0; see the repository LICENSE.
-/
module

public import QuantumComputation.Algorithms.Grover.Amplitude

@[expose] public section

/-!
# Multi-target Grover phase queries

A finite set of marked computational basis indices defines a diagonal
unitary. The existing Hadamard and diffuser then give a native Grover
circuit. A two-coordinate recurrence describes all amplitudes exactly:
marked and unmarked coordinates remain uniform within their classes.

No ranking, stopping schedule or query-complexity claim is needed here.
The phase oracle is the direct diagonal unitary, not the marker-ancilla
parallel oracle used by the separate search specifications.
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

/-- Exact uniformity of the actual circuit's marked Born masses at
every iteration count, even when the total marked mass is zero. -/
theorem born_marked_eq (S : Finset (Fin d)) (t : ℕ) {i j : Fin d}
    (hi : i ∈ S) (hj : j ∈ S) : born S t i = born S t j := by
  simp only [born, column]
  change mass S t i = mass S t j
  rw [targetMass S t hi, targetMass S t hj]

/-- Conditional on observing a marked item with positive total marked
mass, the observed index is uniform on the marked set for every length. -/
theorem born_uniform (S : Finset (Fin d)) (t : ℕ) {i : Fin d}
    (hi : i ∈ S) (hp : 0 < ∑ j ∈ S, born S t j) :
    born S t i / (∑ j ∈ S, born S t j) = 1 / (S.card : ℝ) := by
  simp only [born, column] at hp ⊢
  exact uniform S t hi hp

/-- The existing singleton oracle is the one-target instance. -/
theorem mark_singleton (i : Fin d) : mark {i} = Grover.oracleUnitary i := by
  apply Subtype.ext
  simp [mark, Grover.oracleUnitary, Grover.oracleMatrix]

/-- The singleton multi-target circuit is exactly the existing Grover
matrix, not merely a distribution with the same success probability. -/
theorem circuit_singleton (i : Fin d) (t : ℕ) :
    (circuit {i} t).val = Grover.groverMatrix i t := by
  rw [Grover.groverMatrix_eq_pow_mul_hadamard]
  unfold circuit
  rw [mark_singleton]
  rfl

/-- The existing singleton success law is recovered without changing its
normalization or query convention. -/
theorem born_singleton (i : Fin d) (t : ℕ) :
    born {i} t i = Grover.p_succ t d := by
  have h := Grover.grover_success_matrix_entry i t
  rw [← circuit_singleton, conjTranspose_compProj_mul_apply] at h
  apply Complex.ofReal_injective
  simpa only [born, Complex.normSq_eq_conj_mul_self, starRingEnd_apply] using h

/-- If every index is marked, the actual circuit's Born law is uniform. -/
theorem born_all_marked (t : ℕ) (i : Fin d) :
    born Finset.univ t i = 1 / ((2 ^ m : ℕ) : ℝ) := by
  have h := normalized (Finset.univ : Finset (Fin d)) t
  have he : (∑ j : Fin d, born Finset.univ t j) = ∑ _j : Fin d, born Finset.univ t i :=
    sum_congr rfl fun j _ => born_marked_eq _ _ (by simp) (by simp)
  rw [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply (eq_div_iff (by positivity : ((2 ^ m : ℕ) : ℝ) ≠ 0)).2
  rw [mul_comm]
  exact h

/-- No conditioning claim is made on this empty event. -/
theorem born_empty_marked (t : ℕ) : ∑ i ∈ (∅ : Finset (Fin d)), born ∅ t i = 0 := by simp

/-- Nonempty marked sets can have zero success probability.
With three marked indices out of four, one Grover iteration sends all
marked amplitudes to zero. The positivity premise in born_uniform is real. -/
theorem born_three_of_four_zero (S : Finset (Fin (2 ^ 2))) (hS : S.card = 3) :
    ∑ i ∈ S, born (m := 2) S 1 i = 0 := by
  simp only [born, column]
  change success S 1 = 0
  rw [total, hS]
  norm_num [amps]

end MultiSearch

end
