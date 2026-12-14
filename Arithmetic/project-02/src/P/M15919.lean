import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry v861911 w919280 Filter

namespace w472446
variable {X : Scheme.{0}} [IsIntegral X] {y : X} {f g : X.functionField}

theorem v964276 (h : w784698 y f) (h' : w784698 y g) : w784698 y (f / g) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem w595605 {A B S : Type} [CommRing A] [CommRing B] [CommRing S] [Algebra A B] (φ : B →+* S)
    (hφ : Function.Surjective φ) (h : (φ.comp (algebraMap A B)).FormallyUnramified) (p : Ideal B) [p.IsPrime] (a : B)
    (k : ∀ b, φ b = 0 → ∃ s ∉ p, ∃ r, s * b = r * a) : Algebra.FormallyUnramified A
      (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) a}) := by
  let I := Ideal.span {algebraMap B (Localization.AtPrime p) a}
  let ρ := (Ideal.Quotient.mk I).comp (algebraMap B _)
  have le : RingHom.ker φ ≤ RingHom.ker ρ := fun b hb => by
    obtain ⟨s, hs, r, e⟩ := k b hb
    refine Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.unit_mul_mem_iff_mem I
      (IsLocalization.map_units (M := p.primeCompl) _ ⟨s, hs⟩)).1 ?_)
    exact Ideal.mem_span_singleton'.2 ⟨algebraMap B _ r, by rw [← map_mul, ← map_mul, e]⟩
  have e := φ.liftOfSurjective_comp hφ ⟨ρ, le⟩
  have u : ρ.FormallyUnramified := (RingHom.FormallyUnramified.holdsForLocalization _ p.primeCompl).comp
    (.of_surjective Ideal.Quotient.mk_surjective)
  have := h.comp (RingHom.FormallyUnramified.of_comp (e.symm.subst u))
  rw [← RingHom.comp_assoc, e] at this
  exact RingHom.formallyUnramified_algebraMap.1 this

theorem w256622 (l : w246068) (I : X.IdealSheafData) (U V : X.affineOpens) (hU : y ∈ U.1) (hV : y ∈ V.1) (w395157 w769639)
    {a : Γ(X, U.1)} (k : I.ideal U = Ideal.span {a}) {b : Γ(X, V.1)} (hb : b ∈ I.ideal V) : ∃ c ∈ w461946 y,
      c * X.presheaf.germ U.1 (genericPoint X) w395157 a = X.presheaf.germ V.1 (genericPoint X) w769639 b := by
  obtain ⟨W, hW, m, le⟩ := exists_isAffineOpen_mem_and_subset (U := U.1 ⊓ V.1) ⟨hU, hV⟩
  have l1 : W ≤ U.1 := fun _ h => (le h).1
  have w079641 : W ≤ V.1 := fun _ h => (le h).2
  have w327204 : genericPoint X ∈ W := (genericPoint_specializes y).mem_open W.2 m
  have := Ideal.mem_map_of_mem (X.presheaf.map (homOfLE w079641).op).hom hb
  rw [(I.map_ideal' (U := ⟨W, hW⟩) (homOfLE w079641).op).trans (I.map_ideal' (U := ⟨W, hW⟩) (homOfLE l1).op).symm, k,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at this
  obtain ⟨c, e⟩ := this
  refine ⟨_, ((l X).2.2 W w327204 c y m).1, ?_⟩
  rw [← X.presheaf.germ_res_apply (homOfLE l1) _ w327204, ← X.presheaf.germ_res_apply (homOfLE w079641) _ w327204, ← e, map_mul]

end w472446
open w472446

theorem w472446 : w590239 := by
  intro b T E Φ χ a y hy m u
  have l := (b.w546907 Φ.X).2.2 χ.U χ.mem
  let γ : χ.B →+* Φ.X.presheaf.stalk y := (Φ.X.presheaf.germ χ.U y hy).hom
  let p : Ideal χ.B := (IsLocalRing.maximalIdeal _).comap γ
  have hp : ∀ s : χ.B, s ∉ p ↔ w784698 y (χ.ι s) := fun s =>
    IsLocalRing.notMem_maximalIdeal.trans ((Scheme.mem_basicOpen _ _ y hy).symm.trans (l s y hy).2.symm)
  obtain ⟨n, n'⟩ := div_ne_zero_iff.1 u.1
  refine (hp _).1 (T _ _ χ.δ χ.w829620 p a (by_contra fun h => ?_) (w595605 (B := χ.B)
    (S := Γ(Φ.Z, Φ.z ⁻¹ᵁ χ.U)) (Φ.z.app χ.U).hom (Φ.z.app_surjective _ χ.affine) ?_ p a fun c hc => ?_))
  · have := v964276 ((hp a).1 h) u
    rw [div_div_cancel₀ n] at this
    exact ((E Φ).2.2 y).2.1 this m
  · have := ((Φ.z ≫ Φ.π).etale_appLE χ.w250295 (χ.affine.preimage Φ.z) fun _ h => χ.le h).formallyUnramified
    rw [← Scheme.Hom.appLE_comp_appLE Φ.z Φ.π χ.V χ.U _ χ.le le_rfl, Scheme.Hom.appLE_eq_app] at this
    exact this
  · obtain ⟨U, h, a', m', k, u'⟩ := Φ.w399135 y
    obtain ⟨d, hd, e⟩ := w256622 b.w546907 Φ.z.ker U ⟨χ.U, χ.affine⟩ m' hy h χ.mem k (b := c)
      ((Φ.z.ker_apply ⟨χ.U, χ.affine⟩).ge hc)
    have r : χ.ι c / χ.ι a ∈ w461946 y := by
      have := mul_mem hd (v964276 (u' y m') u).2.1
      rwa [div_div_div_cancel_right₀ n', ← mul_div_assoc, e] at this
    obtain ⟨_, ⟨_, s, rfl⟩, s0, s1, _, r, e'⟩ :=
      ((b.sections' ℚ Φ.X (Φ.π ≫ Φ.b) χ.U χ.mem).2.2 χ.affine).1 y hy _ r
    have inj : Function.Injective χ.ι := germ_injective_of_isIntegral Φ.X _ χ.mem
    have e'' : χ.ι r = χ.ι s * (χ.ι c / χ.ι a) := e'
    exact ⟨s, (hp s).2 ⟨s0, (l s y hy).1, s1⟩, r, inj ((χ.ι.map_mul s c).trans (.trans (by
      rw [e'', mul_assoc, div_mul_cancel₀ _ n]) (χ.ι.map_mul r a).symm))⟩

end w439130.w285463.v296206
