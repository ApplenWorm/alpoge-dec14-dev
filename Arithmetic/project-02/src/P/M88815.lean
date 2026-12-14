import Mathlib

noncomputable section

open Polynomial

namespace w439130.w705092.w151119.w438592.w226772.w675404

theorem w122068 {A : Type} [CommRing A] (I : Ideal A) [IsAdicComplete I A] (f : A[X]) (a₀ : A)
    (h₁ : f.eval a₀ ∈ I) (h₂ : IsUnit (f.derivative.eval a₀)) : ∃ a, f.IsRoot a ∧ a - a₀ ∈ I := by
  have w522282 : ∀ b, b - a₀ ∈ I → IsUnit (f.derivative.eval b) := by
    intro b hb
    obtain ⟨u, hu⟩ := h₂
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub b a₀ f.derivative
    have w062432 : f.derivative.eval b - f.derivative.eval a₀ ∈ Ideal.jacobson (⊥ : Ideal A) :=
      IsAdicComplete.le_jacobson_bot I (hq ▸ I.mul_mem_right q hb)
    have hsplit : (u : A) * ((f.derivative.eval b - f.derivative.eval a₀) * ↑u⁻¹ + 1) =
        f.derivative.eval b := by
      rw [← hu]
      linear_combination (f.derivative.eval b - ↑u) * u.mul_inv
    exact hsplit ▸ u.isUnit.mul (Ideal.mem_jacobson_bot.mp w062432 _)
  set w053241 : A → A := fun b => b - f.eval b * Ring.inverse (f.derivative.eval b) with w347575
  have move : ∀ b, w053241 b - b = -(f.eval b * Ring.inverse (f.derivative.eval b)) := fun b => by
    rw [w347575]; ring
  have w641508 : ∀ (n : ℕ) (b : A), b - a₀ ∈ I → f.eval b ∈ I ^ (n + 1) →
      w053241 b - b ∈ I ^ (n + 1) ∧ f.eval (w053241 b) ∈ I ^ (n + 2) := by
    intro n b hb hfb
    have w424931 : w053241 b - b ∈ I ^ (n + 1) := move b ▸ (Ideal.neg_mem_iff _).mpr (Ideal.mul_mem_right _ _ hfb)
    refine ⟨w424931, ?_⟩
    obtain ⟨r, hr⟩ := Polynomial.binomExpansion f b (w053241 b - b)
    have w745081 : f.eval b + f.derivative.eval b * (w053241 b - b) = 0 := by
      rw [move, mul_neg, mul_left_comm, Ring.mul_inverse_cancel _ (w522282 b hb), mul_one,
        add_neg_cancel]
    rw [add_sub_cancel, w745081, zero_add] at hr
    rw [hr]
    have hsq : (w053241 b - b) ^ 2 ∈ I ^ ((n + 1) * 2) := pow_mul I (n + 1) 2 ▸ Ideal.pow_mem_pow w424931 2
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) hsq)
  set seq : ℕ → A := fun n => w053241^[n] a₀ with hseq
  have w850141 : ∀ n, seq (n + 1) = w053241 (seq n) := fun n => Function.iterate_succ_apply' w053241 n a₀
  have w483221 : ∀ n, seq n - a₀ ∈ I ∧ f.eval (seq n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [hseq], by simpa [hseq] using h₁⟩
    | succ n ih =>
      obtain ⟨w399197, w107972⟩ := w641508 n (seq n) ih.1 ih.2
      rw [w850141]
      refine ⟨?_, w107972⟩
      have hsum : w053241 (seq n) - a₀ = (w053241 (seq n) - seq n) + (seq n - a₀) := by ring
      exact hsum ▸ I.add_mem (Ideal.pow_le_self n.succ_ne_zero w399197) ih.1
  have w436176 : ∀ m : ℕ, (I ^ m • ⊤ : Submodule A A) = I ^ m := fun m => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have w257306 : ∀ {m n : ℕ}, m ≤ n → seq m ≡ seq n [SMOD (I ^ m • ⊤ : Submodule A A)] := by
    intro m n hmn
    rw [SModEq.sub_mem, w436176]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k w062960 ih =>
      have hdiff : seq m - seq (k + 1) = (seq m - seq k) - (w053241 (seq k) - seq k) := by
        rw [w850141]; ring
      rw [hdiff]
      exact Ideal.sub_mem _ ih (Ideal.pow_le_pow_right (by omega)
        (w641508 k (seq k) (w483221 k).1 (w483221 k).2).1)
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' seq w257306
  have close : ∀ n, seq n - a ∈ I ^ n := fun n => by
    have := ha n
    rwa [SModEq.sub_mem, w436176] at this
  refine ⟨a, ?_, ?_⟩
  · refine IsHausdorff.haus' (I := I) (f.eval a) fun n => ?_
    rw [SModEq.sub_mem, sub_zero, w436176]
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (seq n) a f
    have w965006 : f.eval a = f.eval (seq n) - (seq n - a) * q := by rw [← hq]; ring
    rw [w965006]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) (w483221 n).2)
      (Ideal.mul_mem_right _ _ (close n))
  · have hsum : a - a₀ = (seq 1 - a₀) - (seq 1 - a) := by ring
    rw [hsum]
    exact I.sub_mem (w483221 1).1 (by simpa using close 1)

theorem w409434 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v : σ → A) (k : σ) :
    derivative (MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G) =
      MvPolynomial.aeval (fun j => if j = k then X else C (v j)) (MvPolynomial.pderiv k G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, derivative_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X]
    by_cases h : n = k
    · subst h
      simp
      ring
    · simp [h, mul_comm]

theorem w165198 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v : σ → A) (k : σ) (a : A) :
    (MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G).eval a =
      MvPolynomial.aeval (Function.update v k a) G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, eval_mul, hp, map_mul]
    by_cases h : n = k
    · subst h
      simp
    · simp [h]

theorem w391422 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v w : σ → A) (k : σ) (hvw : ∀ j ≠ k, v j = w j)
    (w573381 : MvPolynomial.aeval v G = 0) (hw : MvPolynomial.aeval w G = 0)
    (hu : IsUnit (MvPolynomial.aeval v (MvPolynomial.pderiv k G)))
    (hd : w k - v k ∈ Ideal.jacobson (⊥ : Ideal A)) : v = w := by
  set f := MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G with hf
  have hw' : w = Function.update v k (w k) := by
    funext j
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h, hvw j h]
  obtain ⟨c, hc⟩ := binomExpansion f (v k) (w k - v k)
  rw [add_sub_cancel, hf, w165198, w165198, ← hw', hw, Function.update_eq_self,
    w573381, ← hf, w409434, w165198, Function.update_eq_self, zero_add] at hc
  obtain ⟨u, hu'⟩ := hu
  have hunit : IsUnit (MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k)) := by
    have h1 := (Ideal.mem_jacobson_bot.mp hd) (↑u⁻¹ * c)
    have : MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k) =
        ↑u * ((w k - v k) * (↑u⁻¹ * c) + 1) := by
      rw [← hu']
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (↑u : A) (w k - v k), mul_assoc, ← mul_assoc (↑u : A),
        Units.mul_inv, one_mul]
      ring
    rw [this]
    exact u.isUnit.mul h1
  have w579418 : (w k - v k) = 0 := by
    have : (MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k)) * (w k - v k) = 0 := by
      linear_combination -hc
    exact (hunit.mul_right_eq_zero).mp this
  rw [hw']
  funext j
  by_cases h : j = k
  · subst h; simp only [Function.update_self]; exact (sub_eq_zero.mp w579418).symm
  · rw [Function.update_of_ne h, hvw j h]

end w439130.w705092.w151119.w438592.w226772.w675404
