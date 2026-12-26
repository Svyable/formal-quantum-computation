module

public import QuantumComputation.QuantumHoareLogic.ResourceCounting.Lossless
public import QuantumComputation.QuantumHoareLogic.ResourceCounting.CostBounds
public import QuantumComputation.Primitives.Measure
public import QuantumComputation.Algorithms.Grover.AdaptiveSearch

/-!
# Verified QProg compilation of randomized Grover trials

The classical register stores measurement outcomes and finally the chosen index.
Continuation programs encode the incumbent. Uniform choices use general measurements.
The cost model counts primitive operations, including each threshold phase and
verification assignment. It does not count classical dispatch or gate synthesis.
-/

@[expose] public section

noncomputable section
namespace MultiSearch.Control
open Operator QProg ResourceCounting
open scoped Matrix ComplexOrder MatrixOrder NNReal
variable {D : ℕ} [NeZero D]

/-- Charge every primitive, including the classical verification assignment. -/
def model (D : ℕ) : CostModel D where
  assignmentCost := 1
  measurementCost := fun _ => 1
  unitaryCost := fun _ => 1
  resetCost := 1

/-- Programs with a single integer register. -/
abbrev Code (D : ℕ) := QProg Unit D

/-- The final register does not hold the specified index. -/
def bad (a : Fin D) : CQAssertion (Store Unit) D :=
  fun σ => Observable.ofProp (σ () ≠ (a.val : ℤ))

/-- Matrix of the weakest precondition for a wrong answer. -/
def value (a : Fin D) (c : Code D) (σ : Store Unit) :=
  (wp c (bad a) σ).1.mat

/-- A lossless program with a cost certificate and input-independent error. -/
structure Pack (a : Fin D) (b : ℕ) where
  /-- The compiled continuation, including its final register write. -/
  code : Code D
  /-- Probability of an incorrect answer on any normalized input. -/
  err : ℝ
  loss : Lossless code
  cost : CostBound (model D) code b
  spec : ∀ σ, value a code σ = (err : ℂ) • (1 : Operator D)

variable {a : Fin D} {b c n : ℕ}

/-- Increase the certified budget without changing the program. -/
def widen (P : Pack a b) (h : b ≤ c) : Pack a c :=
  { P with cost := P.cost.mono (by exact_mod_cast h) }

/-- Write the incumbent into the output register. -/
def finish (a i : Fin D) : Pack a 1 where
  code := .assign () (fun _ => i.val)
  err := if i = a then 0 else 1
  loss := .assign _ _
  cost := by simpa [model] using
    (CostBound.assign (model D) () (fun _ => (i.val : ℤ)))
  spec := by
    intro σ
    by_cases h : i = a <;>
      simp [value, wp, bad, Store.subst, Observable.ofProp, Fin.val_inj, h]

/-- Dispatch on a classical measurement outcome. -/
def route (K : Fin n → Code D) : List (Fin n) → Code D
  | [] => .skip
  | i :: l => .qIf (fun σ => σ () = (i.val : ℤ)) (K i) (route K l)

lemma route_loss (K : Fin n → Pack a b) (l : List (Fin n)) :
    Lossless (route (fun i => (K i).code) l) := by
  induction l with
  | nil => exact .skip
  | cons i l ih => exact Lossless.qIf _ (K i).loss ih

lemma route_cost (K : Fin n → Pack a b) (l : List (Fin n)) :
    CostBound (model D) (route (fun i => (K i).code) l) b := by
  induction l with
  | nil => exact (CostBound.skip_zero _).mono (by simp)
  | cons i l ih =>
    rw [route]
    simpa only [max_self] using
      (CostBound.qIf (fun σ => σ () = (i.val : ℤ)) (K i).cost ih)

lemma route_wp (K : Fin n → Pack a b) (l : List (Fin n)) (i : Fin n) (hi : i ∈ l)
    (σ : Store Unit) (hs : σ () = (i.val : ℤ)) :
    value a (route (fun j => (K j).code) l) σ = ((K i).err : ℂ) • (1 : Operator D) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    by_cases h : i = j
    · subst j; simpa [value, route, wp, hs] using (K i).spec σ
    · simpa [value, route, wp, hs, Fin.val_inj, h] using ih (by simpa [h] using hi)

/-- Measure and run the continuation selected by the outcome. -/
def readout (μ : CompleteMeasurement D n) (K : Fin n → Pack a b) : Code D :=
  .qSeq (.qMeasure () μ.toMeasurement) (route (fun i => (K i).code) (List.finRange n))

lemma read_loss (μ : CompleteMeasurement D n) (K : Fin n → Pack a b) :
    Lossless (readout μ K) := .seq (.qMeasure _ μ) (route_loss K _)

lemma read_cost (μ : CompleteMeasurement D n) (K : Fin n → Pack a b) :
    CostBound (model D) (readout μ K) ((1 : ℝ≥0) + b) := by
  simpa [readout, model] using (CostBound.seq
    (CostBound.qMeasure (model D) () μ.toMeasurement) (route_cost K (List.finRange n)))

lemma read_wp (μ : CompleteMeasurement D n) (K : Fin n → Pack a b) (σ : Store Unit) :
    value a (readout μ K) σ =
      ∑ i, ((K i).err : ℂ) • ((μ.val i)ᴴ * μ.val i) := by
  unfold value readout
  rw [wp, wp, CQAssertion.qMeasure_coe, HermitianMat.mat_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
  have e := route_wp K (List.finRange n) i (by simp)
    (σ.subst () (↑i.val)) (by simp)
  unfold value at e
  rw [e]
  simp

/-- One Kraus operator for a uniform classical draw. -/
def uniformK (D n : ℕ) : Operator D := ((Real.sqrt n : ℂ)⁻¹) • (1 : Operator D)

lemma uniform_sq (D n : ℕ) :
    (uniformK D n)ᴴ * uniformK D n = (n : ℂ)⁻¹ • (1 : Operator D) := by
  simp only [uniformK, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, smul_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]

/-- Uniform randomness implemented by a complete measurement. -/
def lottery (D n : ℕ) (h : 0 < n) : CompleteMeasurement D n :=
  ⟨fun _ => uniformK D n, by
    simp only [uniform_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]⟩

/-- Sample a uniform index and invoke its continuation. -/
def choose (h : 0 < n) (K : Fin n → Pack a b) : Pack a (1 + b) where
  code := readout (lottery D n h) K
  err := (∑ i, (K i).err) / n
  loss := read_loss _ _
  cost := by simpa using read_cost (lottery D n h) K
  spec := by
    intro σ
    rw [read_wp]
    simp only [lottery, uniform_sq, smul_smul, ← Finset.sum_smul, ← Finset.sum_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum, Complex.ofReal_natCast,
      div_eq_mul_inv]

variable {m : ℕ}
local notation "d" => 2 ^ m

/-- Prepare the uniform state and perform the specified number of Grover iterations. -/
def gates (S : Finset (Fin d)) : ℕ → Code d
  | 0 => .qAssign hadamardUnitary
  | t + 1 => .qSeq (gates S t) (.qSeq (.qAssign (mark S)) (.qAssign Grover.diffuserUnitary))

lemma gates_loss (S : Finset (Fin d)) (t : ℕ) : Lossless (gates S t) := by
  induction t with
  | zero => exact .qAssign _
  | succ t ih => exact .seq ih (.seq (.qAssign _) (.qAssign _))

lemma gates_cost (S : Finset (Fin d)) (t : ℕ) :
    CostBound (model d) (gates S t) (1 + 2 * t : ℝ≥0) := by
  induction t with
  | zero => simpa [model, gates] using
      (CostBound.qAssign (Var := Unit) (model d) hadamardUnitary)
  | succ t ih =>
    rw [gates, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc]
    apply ih.seq
    simpa [model, one_add_one_eq_two] using
      ((CostBound.qAssign (Var := Unit) (model d) (mark S)).seq
        (CostBound.qAssign (model d) Grover.diffuserUnitary))

lemma gates_wp (S : Finset (Fin d)) (t : ℕ) (θ : CQAssertion (Store Unit) d) :
    wp (gates S t) θ = θ.qAssign (circuit S t) := by
  induction t generalizing θ with
  | zero => simp [gates, circuit]
  | succ t ih =>
    simp only [gates, wp, ih, CQAssertion.qAssign_qAssign, circuit, pow_succ', mul_assoc]

variable {z : Fin (2 ^ m)}

/-- Reset, run the circuit and measure in the computational basis. -/
def draw (S : Finset (Fin d)) (t : ℕ) (K : Fin d → Pack z b) : Code d :=
  .qSeq .qSet (.qSeq (gates S t) (readout compCompleteMeasurement K))

lemma draw_wp (S : Finset (Fin d)) (t : ℕ) (K : Fin d → Pack z b) (σ : Store Unit) :
    value z (draw S t K) σ = (↑(∑ i, born S t i * (K i).err) : ℂ) • (1 : Operator d) := by
  unfold value draw
  rw [wp, wp, wp, gates_wp, CQAssertion.qSet_apply_mat, CQAssertion.qAssign_apply_mat]
  have e := read_wp compCompleteMeasurement K σ
  unfold value at e
  rw [e, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((circuit S t).valᴴ * ((↑(K i).err : ℂ) • ((compProj i)ᴴ * compProj i)) *
    (circuit S t).val) 0 0 = _
  rw [compProj_conjTranspose, compProj_mul_self, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, born, Complex.normSq_eq_conj_mul_self]
  simp [compProj, Matrix.mul_apply, Matrix.single_apply, ite_and]
  ring

/-- Certify the continuation-weighted Born law and cost of a fresh trial. -/
def runTrial (S : Finset (Fin d)) (t : ℕ) (K : Fin d → Pack z b) :
    Pack z (3 + 2 * t + b) where
  code := draw S t K
  err := ∑ i, born S t i * (K i).err
  loss := .seq .qSet (.seq (gates_loss S t) (read_loss _ _))
  cost := by
    have h := (CostBound.qSet (model d)).seq ((gates_cost S t).seq
      (read_cost compCompleteMeasurement K))
    unfold draw
    apply h.mono
    simp only [model, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul]
    exact le_of_eq (by ring)
  spec := draw_wp S t K

/-- Charge a classical comparison before branching on its result. -/
def verify (p : Prop) [Decidable p] (yes no : Pack a b) : Pack a (1 + b) where
  code := .qSeq (.assign () (fun _ => if p then 1 else 0))
    (.qIf (fun σ => σ () = 1) yes.code no.code)
  err := if p then yes.err else no.err
  loss := .seq (.assign _ _) (.qIf _ yes.loss no.loss)
  cost := by
    simpa [model] using ((CostBound.assign (model D) () (fun _ => if p then 1 else 0)).seq
      (CostBound.qIf (fun σ => σ () = 1) yes.cost no.cost))
  spec := by
    intro σ
    by_cases h : p
    · simpa [value, wp, h] using yes.spec (σ.subst () (fun _ => 1))
    · simpa [value, wp, h] using no.spec (σ.subst () (fun _ => 0))

/-- Choose between two programs with equal probabilities. -/
def coin (yes no : Pack a b) : Pack a (1 + b) :=
  choose (by decide : 0 < 2) fun i => if i = 0 then yes else no

lemma coin_err (yes no : Pack a b) :
    (coin yes no).err = (yes.err + no.err) / 2 := by
  simp [coin, choose, Fin.sum_univ_two]

/-- Mix direct sampling with a random-length trial and verify the candidate. -/
def attempt (S : Finset (Fin d)) (M : ℕ) (hM : 0 < M)
    (Y : Fin d → Pack z b) (N : Pack z b) : Pack z (6 * M + b) :=
  let K := fun i => verify (i ∈ S) (Y i) N
  let L := choose hM (fun i => widen (runTrial S i.val K)
    (show 3 + 2 * i.val + (1 + b) ≤ 2 + 2 * M + b by omega))
  let R := widen (runTrial S 0 K) (show 3 + 2 * 0 + (1 + b) ≤ 1 + (2 + 2 * M + b) by omega)
  widen (coin R L) (by omega)

end MultiSearch.Control
end
