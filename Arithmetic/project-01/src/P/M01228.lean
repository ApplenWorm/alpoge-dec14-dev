import Mathlib

set_option autoImplicit false
namespace w675311.w086613
open MvPolynomial

theorem den {k K ι : Type} [Field k] [Field K] [Algebra k K] {τ : ι → K} {a : K}
    (h : IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) a) : ∃ Q : Polynomial (MvPolynomial ι k), aeval τ Q.leadingCoeff ≠ 0 ∧
      Q.eval₂ (aeval τ : MvPolynomial ι k →ₐ[k] K).toRingHom a = 0 := by
  obtain ⟨p, p0, hp⟩ := IntermediateField.isAlgebraic_adjoin_iff.1 h
  have e := Algebra.adjoin_range_eq_range_aeval k τ
  let f : MvPolynomial ι k →+* Algebra.adjoin k (Set.range τ) :=
    (aeval τ : MvPolynomial ι k →ₐ[k] K).toRingHom.codRestrict _ fun P => e.ge ⟨P, rfl⟩
  obtain ⟨q, rfl, dg⟩ := Polynomial.exists_degree_eq_of_mem_lifts ((Polynomial.mem_lifts p).2
    (Polynomial.map_surjective f (fun b => (e.le b.2).imp fun _ h => Subtype.ext h) p))
  refine ⟨q, fun z => Polynomial.leadingCoeff_ne_zero.2 p0 ?_, ?_⟩
  · rw [Polynomial.leadingCoeff, ← Polynomial.natDegree_eq_of_degree_eq dg, Polynomial.coeff_map]
    exact Subtype.ext z
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hp
    exact hp

theorem ev {k A ι κ : Type} [Field k] [CommRing A] [Algebra k A] (T : κ → MvPolynomial ι k) (y : ι → A) (Q : Polynomial (MvPolynomial κ k))
    (i : ι) : aeval y (Q.eval₂ (aeval T : MvPolynomial κ k →ₐ[k] MvPolynomial ι k).toRingHom (X i)) =
      Q.eval₂ (aeval fun a => aeval y (T a) : MvPolynomial κ k →ₐ[k] A).toRingHom (y i) := by
  refine (Polynomial.hom_eval₂ Q _ (aeval y : MvPolynomial ι k →ₐ[k] A).toRingHom _).trans ?_
  rw [← comp_aeval]
  congr 1
  exact aeval_X y i

theorem w228561 {K ι κ : Type} [Field K] [CharZero K] [Fintype ι] (T : κ → MvPolynomial ι ℚ) (x : ι → K)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun a => aeval x (T a))) (x i)) :
    ∃ (u : MvPolynomial ι ℚ) (Q : ι → Polynomial (MvPolynomial κ ℚ)), aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ∀ i,
        aeval (fun a => aeval y (T a)) (Q i).leadingCoeff ≠ 0 ∧
          (Q i).eval₂ (aeval fun a => aeval y (T a) : MvPolynomial κ ℚ →ₐ[ℚ] F).toRingHom (y i) = 0 := by
  choose Q w087246 w105579 using fun i => den (h i)
  refine ⟨∏ i, aeval T (Q i).leadingCoeff, Q, ?_, fun F _ _ y hy hu i => ⟨?_, (ev T y _ i).symm.trans (hy _ ((ev T x _ i).trans (w105579 i)))⟩⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [comp_aeval_apply]; exact w087246 i
  · rw [map_prod] at hu
    rw [← comp_aeval_apply]
    exact Finset.prod_ne_zero_iff.1 hu i (Finset.mem_univ i)

theorem mono {a c : ℕ} {H : ℝ} (h : 1 ≤ H) (l : a ≤ c) : a * H ^ a ≤ c * H ^ c :=
  mul_le_mul (Nat.cast_le.2 l) (pow_le_pow_right₀ h l) (by positivity) (Nat.cast_nonneg c)

end w675311.w086613
