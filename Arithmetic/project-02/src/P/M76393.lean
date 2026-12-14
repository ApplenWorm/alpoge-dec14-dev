module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField MvPolynomial w596018

private lemma w306198 {σ R S : Type} [Fintype σ] [CommSemiring R]
    [CommSemiring S] [Algebra R S] {H : MvPolynomial σ R} {e : ℕ} (hH : H.IsHomogeneous e)
    (r : S) (x : σ → S) :
    aeval (fun i => r * x i) H = r ^ e * aeval x H := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have := hH (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']

private lemma w543363 {k : Type} [Field k] (V : w596018 k) (x : V.X)
    (s : Γ(V.X, ⊤)) :
    algebraMap (V.X.presheaf.stalk x) V.K ((V.X.presheaf.germ ⊤ x trivial).hom s) =
      (V.X.presheaf.germ ⊤ (genericPoint V.X) trivial).hom s := by
  rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply]
  exact congrArg (fun f => CommRingCat.Hom.hom f s)
    (TopCat.Presheaf.germ_stalkSpecializes V.X.presheaf (U := ⊤) trivial _)

theorem w431038 : w704565 := by
  intro w365541 k _ _ V D F _ _ _ P y hP w107972
  obtain ⟨w, a, hw, w573381, ⟨i₀, hi₀⟩, hy⟩ := w107972
  obtain ⟨b, hb⟩ := V.w531633 P.pt
  obtain ⟨G, e, hG, w378007, w568790⟩ := w365541 k V D P.pt hP
  obtain ⟨c, hc, w344235⟩ := w568790 b hb
  refine ⟨G, e, hG, w378007, ?_⟩
  set H := G.map (algebraMap (𝓞 k) k)
  have hH : H.IsHomogeneous e := hG.map _
  have hinj : Function.Injective (algebraMap (V.X.presheaf.stalk P.pt) V.K) :=
    IsFractionRing.injective _ _
  have hv' : ∀ i, V.coord i = algebraMap _ V.K (a i) * w := fun i => by
    simpa [smul_eq_mul] using w573381 i
  have w110892 : algebraMap _ V.K (a b) ≠ 0 := fun h => V.w979042 b (by rw [hv' b, h, zero_mul])
  have w502249 : ∀ i, V.coord i / V.coord b =
      (algebraMap _ V.K (a b))⁻¹ * algebraMap _ V.K (a i) := fun i => by
    rw [hv', hv', mul_div_mul_right _ _ hw, div_eq_inv_mul]
  have hunit : IsUnit (a b) := by
    obtain ⟨r, hr⟩ := (V.w483615 b P.pt).1 hb i₀
    have : a i₀ = r * a b := hinj (by
      rw [map_mul, hr, w502249, mul_right_comm, inv_mul_cancel₀ w110892, one_mul])
    exact isUnit_of_mul_isUnit_right (this ▸ hi₀)
  let φ : k →+* V.X.presheaf.stalk P.pt := (V.X.presheaf.germ ⊤ P.pt trivial).hom.comp V.const
  have w285175 : (algebraMap _ V.K).comp φ = algebraMap k V.K := by
    ext t
    rw [RingHom.comp_apply, V.algebraMap_eq]
    exact w543363 V P.pt (V.const t)
  have w391614 : eval₂ φ a H = c * a b ^ e := hinj (by
    rw [eval₂_comp_left, w285175, ← aeval_def, map_mul, map_pow, w344235]
    simp_rw [w502249]
    rw [w306198 hH, mul_right_comm, ← mul_pow, inv_mul_cancel₀ w110892,
      one_pow, one_mul]
    rfl)
  let ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  have w207258 : ρ.comp φ = algebraMap k F := RingHom.ext fun t => P.w124410 t
  have w751302 : aeval y H = ρ (eval₂ φ a H) := by
    rw [eval₂_comp_left, w207258, aeval_def]
    congr 1
    funext i
    exact hy i
  rw [w751302, w391614, map_mul, map_pow]
  exact mul_ne_zero (hc.map ρ).ne_zero (pow_ne_zero _ (hunit.map ρ).ne_zero)

end w439130.V.w052580
