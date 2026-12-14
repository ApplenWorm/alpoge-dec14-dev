import P.M95514

noncomputable section
namespace w439130.w611278.w561494.w911207
open CategoryTheory AlgebraicGeometry MvPolynomial w595962

variable {O ι : Type} [CommRing O] {f : MvPolynomial ι O} {d₀ : ℕ} (M : w405970 (Ideal.span {f}))
  {F : Type} [Field F]

private theorem w664470 (hf : f.IsHomogeneous d₀) {k : ι} (a : M.ring k →+* F) (c : F) :
    eval₂ (a.comp ((M.w754557 k).comp C)) (c • fun i => a (M.w754557 k (X i))) f = 0 := by
  have h := RingHom.congr_fun (show a.comp (M.w754557 k) =
      eval₂Hom (a.comp ((M.w754557 k).comp C)) (fun i => a (M.w754557 k (X i))) from
    MvPolynomial.ringHom_ext (fun o => by simp) (fun i => by simp)) f
  simp only [RingHom.comp_apply, coe_eval₂Hom, M.w018069 k f (Ideal.mem_span_singleton_self f), map_zero] at h
  rw [w123946.w607291 hf, ← h, mul_zero]

private theorem w302442 (Q : Spec (.of F) ⟶ M.space.left) : ∃ e y, w115927 M Q e y := by
  have : Subsingleton (Spec (.of F)) := (inferInstance : Subsingleton (PrimeSpectrum F))
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  obtain ⟨k, z, hz⟩ := M.cover (Q x)
  have hr : Set.range Q ⊆ Set.range (M.w667821 k) := by
    rintro _ ⟨x', rfl⟩
    exact ⟨z, by rw [hz, Subsingleton.elim x' x]⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift (M.w667821 k) Q hr)
  refine ⟨a.hom.comp ((M.w754557 k).comp C), fun i => a.hom (M.w754557 k (X i)), k, 1, a.hom, ?_, fun o => rfl,
    fun i => by simp⟩
  rw [CommRingCat.ofHom_hom, ha, IsOpenImmersion.lift_fac]

private theorem w127794 (hf : f.IsHomogeneous d₀) {k l : ι} (a : M.ring k →+* F) (b : M.ring l →+* F)
    (h : Spec.map (CommRingCat.ofHom a) ≫ M.w667821 k = Spec.map (CommRingCat.ofHom b) ≫ M.w667821 l) :
    ∃ t : F, ∀ i, a (M.w754557 k (X i)) = t * b (M.w754557 l (X i)) := by
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  have hw : b (M.w754557 l (X k)) ≠ 0 := by
    have hmem : Spec.map (CommRingCat.ofHom b) x ∈ M.w667821 l ⁻¹ᵁ (M.w667821 k).opensRange := by
      show M.w667821 l (Spec.map (CommRingCat.ofHom b) x) ∈ (M.w667821 k).opensRange
      rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    rw [M.preimage] at hmem
    have w455385 : M.w754557 l (X k) ∉ (Spec.map (CommRingCat.ofHom b) x).asIdeal := hmem
    intro h0
    exact w455385 (by rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal]; exact Ideal.mem_comap.2 (by
      rw [CommRingCat.hom_ofHom, h0]; exact zero_mem _))
  let ψ : MvPolynomial ι O →+* F :=
    eval₂Hom (b.comp ((M.w754557 l).comp C)) ((b (M.w754557 l (X k)))⁻¹ • fun i => b (M.w754557 l (X i)))
  have w727592 : ∀ i, ψ (X i) = (b (M.w754557 l (X k)))⁻¹ * b (M.w754557 l (X i)) := fun i => by simp [ψ]
  have w972214 : ∀ p ∈ Ideal.span {f}, ψ p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, show ψ f = 0 from w664470 M hf b _, mul_zero]
  obtain ⟨a', ha'⟩ := M.lift k F ψ (by rw [w727592]; exact inv_mul_cancel₀ hw) w972214
  have hg := M.glue k l F a' b _ (isUnit_iff_ne_zero.2 (inv_ne_zero hw))
    (fun o => by rw [← RingHom.comp_apply a', ha']; simp [ψ])
    (fun i => by rw [← RingHom.comp_apply a', ha', w727592])
  have heq : a' = a := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (M.w667821 k)).1 (hg.trans h.symm)))
  exact ⟨_, fun i => by rw [← heq, ← RingHom.comp_apply a', ha', w727592]⟩

theorem v566686 : v819083 := by
  intro O ι _ f d₀ M hf F _ Q
  refine ⟨w302442 M Q, fun e y w611094 => ?_⟩
  obtain ⟨k, u, a, hQ, hc, hy⟩ := w611094
  have hy' : y = (u : F) • fun i => a (M.w754557 k (X i)) := funext fun i => by rw [hy]; rfl
  have he : e = a.comp ((M.w754557 k).comp C) := RingHom.ext fun o => (hc o).symm
  refine ⟨fun h0 => u.ne_zero ?_, ?_, ?_, fun Q' y' h' => ?_⟩
  · have := congrFun h0 k
    rw [hy, M.w659158, map_one, mul_one] at this
    exact this
  · rw [hy', he]
    exact w664470 M hf a u
  · rw [hQ, Category.assoc, M.w474781, he, CommRingCat.ofHom_comp, Spec.map_comp]
  · obtain ⟨k', u', a', hQ', hc', w458347⟩ := h'
    constructor
    · intro w038899
      obtain ⟨t, ht⟩ := w127794 M hf a' a (hQ'.symm.trans (w038899.trans hQ))
      refine ⟨u' * t * (u : F)⁻¹, funext fun i => ?_⟩
      rw [w458347, ht, Pi.smul_apply, hy, smul_eq_mul, mul_assoc (_ * t), inv_mul_cancel_left₀ u.ne_zero, mul_assoc]
    · rintro ⟨t, rfl⟩
      have ht : t ≠ 0 := by
        rintro rfl
        have := w458347 k'
        rw [zero_smul, Pi.zero_apply, M.w659158, map_one, mul_one] at this
        exact u'.ne_zero this.symm
      have e1 : ∀ i, (u' : F) * a' (M.w754557 k' (X i)) = t * (u * a (M.w754557 k (X i))) := fun i =>
        (w458347 i).symm.trans (by rw [Pi.smul_apply, hy, smul_eq_mul])
      have hg := M.glue k' k F a' a ((u' : F)⁻¹ * t * u)
        (isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero u'.ne_zero) ht) u.ne_zero))
        (fun o => (hc' o).trans (hc o).symm)
        (fun i => by rw [mul_assoc, mul_assoc, ← e1 i, ← mul_assoc, inv_mul_cancel₀ u'.ne_zero, one_mul])
      rw [hQ', hQ]
      exact hg

end w439130.w611278.w561494.w911207
