module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

namespace w439130.w056416
open MvPolynomial

theorem w332899 {R σ : Type*} [CommRing R] [Fintype σ] (U : σ → MvPolynomial σ R)
    (F : MvPolynomial σ R) :
    aeval (fun t => X t - U t) F - (F - ∑ t, pderiv t F * U t) ∈ Ideal.span (Set.range U) ^ 2 := by
  classical
  set J := Ideal.span (Set.range U)
  have hU : ∀ t, U t ∈ J := fun t => Ideal.subset_span ⟨t, rfl⟩
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : aeval (fun t => X t - U t) (p + q) - (p + q - ∑ t, pderiv t (p + q) * U t) =
        (aeval (fun t => X t - U t) p - (p - ∑ t, pderiv t p * U t)) +
          (aeval (fun t => X t - U t) q - (q - ∑ t, pderiv t q * U t)) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hp hq
  | mul_X p s hp =>
    have hs : ∑ t, pderiv t (p * X s) * U t = X s * ∑ t, pderiv t p * U t + p * U s := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        Pi.single_apply]
      simp [mul_comm, mul_left_comm, add_comm]
    have e : aeval (fun t => X t - U t) (p * X s) - (p * X s - ∑ t, pderiv t (p * X s) * U t) =
        (aeval (fun t => X t - U t) p - (p - ∑ t, pderiv t p * U t)) * (X s - U s) +
          (∑ t, pderiv t p * U t) * U s := by
      rw [hs, map_mul, aeval_X]; ring
    rw [e, pow_two]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (by rw [← pow_two]; exact hp)) (Ideal.mul_mem_mul ?_ (hU s))
    exact sum_mem fun t _ => Ideal.mul_mem_left _ _ (hU t)

theorem w304396 {R S κ ι : Type*} [CommRing R] [CommRing S] (c : R →+* S) (a : ι → S) (t : κ)
    (Q : MvPolynomial (κ ⊕ ι) R) :
    eval₂Hom (C.comp c) (Sum.elim X fun i => C (a i)) (pderiv (Sum.inl t) Q) =
      pderiv t (eval₂Hom (C.comp c) (Sum.elim X fun i => C (a i)) Q) := by
  classical
  set φ := eval₂Hom (C.comp c) (Sum.elim X fun i => C (a i))
  have hX : ∀ s, φ (pderiv (Sum.inl t) (X s)) = pderiv t (φ (X s)) := by
    intro s
    cases s with
    | inl t' => simp [φ, pderiv_X, Pi.single_apply, apply_ite φ]
    | inr i => simp [φ, pderiv_X]
  induction Q using MvPolynomial.induction_on with
  | C r => simp [φ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [Derivation.leibniz, map_mul φ p (X s), Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hX, hp]

end w439130.w056416
