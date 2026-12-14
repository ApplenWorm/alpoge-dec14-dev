import P.M92971
import P.M19391
set_option autoImplicit false

namespace w456828.B.w472507
open MvPolynomial w901613 w077334.w618655
open Fintype (card)
theorem w051283 : w587167 := fun F τ _ _ t a k n ⟨H, h0, b, z⟩ => by
  classical
  let φ : MvPolynomial (Option τ) ℤ →ₐ[ℤ] Polynomial F := aeval fun o => o.elim .X fun s => .C (t s)
  have d : ∀ ρ, φ (pderiv none ρ) = Polynomial.derivative (φ ρ) := fun ρ => by
    induction ρ using MvPolynomial.induction_on with
    | C c => simp
    | add _ _ p q => rw [map_add, map_add, map_add, map_add, p, q]
    | mul_X P i p =>
      rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, Polynomial.derivative_mul, p]
      cases i <;> simp [φ]
  have v : ∀ ρ, (φ ρ).eval a = aeval (fun o : Option τ => o.elim a t) ρ := RingHom.congr_fun
    (f := (Polynomial.evalRingHom a).comp φ.toRingHom) (g := (aeval fun o : Option τ => o.elim a t).toRingHom)
      (ringHom_ext' (Subsingleton.elim _ _) fun i => by cases i <;> simp [φ])
  have e : φ H = (optionEquivLeft ℤ τ H).map (aeval t).toRingHom := RingHom.congr_fun (f := φ.toRingHom)
    (g := (Polynomial.mapRingHom (aeval t).toRingHom).comp (optionEquivLeft ℤ τ).toAlgHom.toRingHom)
      (ringHom_ext' (Subsingleton.elim _ _) fun i => by cases i <;> simp [φ]) H
  obtain ⟨w087246, w105579⟩ := (w283160 τ τ k k 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H b
  have q0 : φ H ≠ 0 := fun o => n ⟨_, Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0), w105579 _,
    (Polynomial.coeff_map (aeval t).toRingHom _).symm.trans (by rw [← e, o, Polynomial.coeff_zero])⟩
  have it : ∀ j, φ ((pderiv none)^[j] H) = Polynomial.derivative^[j] (φ H) ∧ v992012 (2 ^ j * k) ((pderiv none)^[j] H) := fun j => by
    induction j with
    | zero => exact ⟨rfl, by simpa using b⟩
    | succ j p =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', d, p.1, pow_succ', mul_assoc]
      exact ⟨rfl, (w283160 _ τ _ k _ 0).2.2.2.2.2.2.2.2.1 p.2 _⟩
  have x : ∃ j ≤ k, aeval (fun o : Option τ => o.elim a t) ((pderiv none)^[j] H) ≠ 0 := by_contra fun o => by
    have := (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative (n := k) (t := a) q0).2 fun j l =>
      (it j).1 ▸ (v _).trans (by_contra fun r => o ⟨j, l, r⟩)
    have r := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd (φ H) a) q0
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at r
    exact this.not_ge (r.trans (e ▸ Polynomial.natDegree_map_le.trans w087246))
  obtain ⟨j, r⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find x) fun o => (o ▸ Nat.find_spec x).2 z
  obtain ⟨s1, s2⟩ := r ▸ Nat.find_spec x
  rw [Function.iterate_succ_apply'] at s2
  exact ⟨_, (w283160 _ τ _ _ _ 0).1 (Nat.mul_le_mul_right k (Nat.pow_le_pow_right two_pos (j.le_succ.trans s1))) (it j).2,
    by_contra fun o => Nat.find_min x (r ▸ j.lt_succ_self) ⟨j.le_succ.trans s1, o⟩, s2⟩

end w456828.B.w472507
