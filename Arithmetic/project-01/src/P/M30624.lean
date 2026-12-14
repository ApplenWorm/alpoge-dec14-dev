module
public import P.M62118

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open w439130.w611278 MvPolynomial

private theorem w111726 {σ : Type*} (w : σ → ℕ) (s : σ →₀ ℕ) :
    Finsupp.weight w s = 0 ↔ ∀ v ∈ s.support, w v = 0 := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_eq_zero_iff,
    mul_eq_zero, Finsupp.mem_support_iff]
  exact forall_congr' fun v => ⟨fun h w573381 => (h w573381).resolve_left w573381, fun h w573381 => .inr (h w573381)⟩

private theorem w696532 {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (φ : MvPolynomial σ R) :
    weightedHomogeneousComponent w 0 φ = aeval (fun v => if w v = 0 then X v else 0) φ := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w s a rfl),
      aeval_monomial, algebraMap_eq]
    by_cases hs : Finsupp.weight w s = 0
    · simp only [hs, ↓reduceIte, monomial_eq]
      congr 1
      refine Finsupp.prod_congr fun v w573381 => ?_
      simp only [(w111726 w s).mp hs v w573381, ↓reduceIte]
    · simp only [Ne.symm hs, ↓reduceIte]
      obtain ⟨v, w573381, hwv⟩ := not_forall₂.mp (mt (w111726 w s).mpr hs)
      rw [Finsupp.prod, Finset.prod_eq_zero w573381 (by
        simp only [hwv, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp w573381)]), mul_zero]
  | add p q hp hq => simp [hp, hq]

private theorem w476040 (𝒞 : Cone) {y : 𝒞.η}
    {q : Polynomial (MvPolynomial 𝒞.θ ℤ)} (hy : 𝒞.wt y = 0)
    (hq : q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) :
    (q.map constantCoeff).eval₂ C (X (.inr y)) ∈ 𝒞.I := by
  have h := 𝒞.w582376 _ hq 0
  rw [w696532, ← AlgHom.coe_toRingHom,
    Polynomial.hom_eval₂] at h
  convert h using 1
  rw [Polynomial.eval₂_map]
  congr 1
  · ext t <;> simp
  · simp [hy]

theorem w428220 : w397933 := by
  intro 𝒞 y q hy hq A _ z hz
  have h := hz _ (w476040 𝒞 hy hq)
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
  rw [Polynomial.aeval_def, ← h]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

end w439130.w611278.w451509
