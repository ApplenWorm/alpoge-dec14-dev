module
public import P.M62118

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open w439130.w611278 MvPolynomial

private theorem w238236 {σ k : Type*} [CommRing k] (w : σ → ℕ) (z : σ → k)
    (d : σ →₀ ℕ) (a : ℤ) :
    aeval (fun l => Polynomial.C (z l) * Polynomial.X ^ w l) (monomial d a) =
      Polynomial.C (aeval z (monomial d a)) * Polynomial.X ^ Finsupp.weight w d := by
  simp only [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, mul_pow,
    Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, map_prod, map_pow, smul_eq_mul,
    Polynomial.algebraMap_apply, map_mul, mul_comm (w _)]
  ring

private theorem w942250 {σ k : Type*} [CommRing k] (w : σ → ℕ) (z : σ → k)
    (G : MvPolynomial σ ℤ) (m : ℕ) :
    (aeval (fun l => Polynomial.C (z l) * Polynomial.X ^ w l) G).coeff m =
      aeval z (weightedHomogeneousComponent w m G) := by
  classical
  conv_lhs => rw [G.as_sum]
  rw [weightedHomogeneousComponent_apply, map_sum, map_sum, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [w238236, Polynomial.coeff_C_mul_X_pow]
  rcases eq_or_ne m (Finsupp.weight w d) with rfl | h
  · simp
  · simp [h, h.symm]

theorem w269273 : w094601 := by
  intro 𝒞 k _ z hI h0 y hy
  by_contra hzy
  let φ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →ₐ[ℤ] Polynomial k :=
    aeval fun l => Polynomial.C (z l) * Polynomial.X ^ Sum.elim (fun _ => 1) 𝒞.wt l
  have hφ : ∀ G ∈ 𝒞.I, φ G = 0 := fun G hG => Polynomial.ext fun m => by
    rw [w942250, Polynomial.coeff_zero]
    exact hI _ (𝒞.w582376 G hG m)
  have hθ : (φ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* Polynomial k).comp (rename Sum.inl).toRingHom =
      (Polynomial.C.comp (Int.castRingHom k)).comp constantCoeff := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [φ, h0]
  obtain ⟨q, hq, w403134⟩ := 𝒞.integral y
  set u : Polynomial k := Polynomial.C (z (.inr y)) * Polynomial.X ^ 𝒞.wt y
  have hcomp : (q.map ((Int.castRingHom k).comp constantCoeff)).comp u = 0 := by
    have hu : φ (X (.inr y)) = u := by simp [φ, u]
    have h := hφ _ w403134
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, hθ, AlgHom.coe_toRingHom, hu,
      RingHom.comp_assoc] at h
    rwa [Polynomial.comp, Polynomial.eval₂_map]
  have hmonic : (q.map ((Int.castRingHom k).comp constantCoeff)).Monic := hq.map _
  rcases Polynomial.comp_eq_zero_iff.mp hcomp with h | ⟨-, hu⟩
  · exact hmonic.ne_zero h
  · have := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X_pow _ _ hzy] at this
    omega

end w439130.w611278.w451509
