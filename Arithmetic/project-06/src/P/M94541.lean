module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField MvPolynomial w596018

private theorem w306198 {n : ℕ} {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {φ : MvPolynomial (Fin n) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : K)
    (y : Fin n → K) : aeval (fun i => c * y i) φ = c ^ e * aeval y φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have h := hφ (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

private theorem w173319 {k : Type} [Field k] (V : w596018 k)
    {D : V.X.IdealSheafData} (hD : w628910 D) : genericPoint V.X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, w513829⟩ := hD (genericPoint V.X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (V.X.presheaf.stalk (genericPoint V.X)) = 0 :=
      ringKrullDim_eq_zero_of_field V.X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at w513829
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, w513829]; exact Submodule.mem_top)
    (by rwa [V.X.basicOpen_of_isUnit isUnit_one])

private theorem w031162 (hoff : w378706) (hlift : w573405)
    {k : Type} [Field k] [NumberField k] (V : w596018 k)
    {D : V.X.IdealSheafData} (hD : w628910 D) {θ : 𝓞 k} (hθ : θ ≠ 0)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) {r : ℕ}
    (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
    (w477261 : ∀ G e, G.IsHomogeneous e → V.w799776 θ D G →
      G ∈ Ideal.span (Set.range g)) :
    ∃ j, aeval (V.w335257 θ) (g j) ≠ 0 := by
  obtain ⟨G, e, hG, w378007, hunit⟩ := hoff k V D _ (w173319 V hD)
  obtain ⟨b, hb⟩ := V.w531633 (genericPoint V.X)
  obtain ⟨c, hc, w344235⟩ := hunit b hb
  obtain ⟨N, L, hN, hL⟩ := hlift k V D θ hθ hgen
  obtain ⟨g', w172943, w754820, hg'⟩ := hL G e hG w378007 b
  have w075897 : aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
    rw [← w344235]
    exact (hc.map _).ne_zero
  have w055743 : V.coord b / V.coord 0 ≠ 0 := div_ne_zero (V.w979042 b) (V.w979042 0)
  have w269974 : (fun i => V.coord i / V.coord 0) =
      fun i => V.coord b / V.coord 0 * (V.coord i / V.coord b) := by
    funext i
    field_simp [V.w979042 i, V.w979042 b, V.w979042 0]
  have w107972 : aeval (V.w335257 θ) g' = N * (V.coord b / V.coord 0) ^ L *
      ((V.coord b / V.coord 0) ^ e *
        aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))) := by
    rw [← w306198 (hG.map _), ← w269974]
    exact hg' V.K _
  have w713276 : aeval (V.w335257 θ) g' ≠ 0 := by
    rw [w107972]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (pow_ne_zero _ w055743))
      (mul_ne_zero (pow_ne_zero _ w055743) w075897)
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range g) ≤ RingHom.ker (aeval (R := ℤ) (V.w335257 θ)) :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.2 (h j))
  exact w713276 (RingHom.mem_ker.1 (hle (w477261 g' (e + L) w172943 w754820)))

theorem w538884 : w984743 := by
  intro hprim w743713 hrank w197245 hoff hlift hfin k _ _ V D hD
  obtain ⟨θ, hθ, hgen⟩ := hprim k
  obtain ⟨r, g, deg, hhom, w307406, w477261⟩ := hfin k V D θ
  exact ⟨⟨θ, hθ, hgen, w743713 k V θ hθ hgen,
    Classical.choice (w197245 k V.K V.dim (hrank k V)), r, g, deg, hhom, w307406, w477261,
    w031162 hoff hlift V hD hθ hgen g w477261⟩⟩

end w439130.V.w052580
