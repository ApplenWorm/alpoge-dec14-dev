import P.M11475

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField w681870

namespace w118317

instance w323020 {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : w873680 R) [IsCommMonObj G.X] : IsCommMonObj (v288993 e G).X :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom e))).mapCommMon.obj (CommMon.mk G.X)).comm

lemma w358658 {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : w873680 R) (h : w086029 G.X) : w086029 (v288993 e G).X := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom _)),
    inferInstanceAs (QuasiCompact (pullback.snd G.X.hom _))⟩

lemma w250152 (bp : w118625) {R : Type} [CommRing R] (G : w873680 R)
    (k : Type) [Field k] (e : R →+* k) (n : ℕ) (hT : w272833 (v288993 e G) n)
    (Ω : Type) [Field Ω] (w652736 : R →+* Ω) (ψ : k →+* Ω) (h : ψ.comp e = w652736) :
    {P : Over.mk (Spec.map (CommRingCat.ofHom w652736)) ⟶ G.X | P ^ n = 1}.Finite := by
  subst h
  let := ψ.toAlgebra
  obtain ⟨φ, -⟩ := bp R k e G (Spec (.of Ω)) (Spec.map (CommRingCat.ofHom ψ))
    (Spec.map (CommRingCat.ofHom (ψ.comp e))) (by rw [CommRingCat.ofHom_comp, Spec.map_comp])
  refine ((hT Ω).image φ).subset ?_
  intro P hP
  refine ⟨φ.symm P, ?_, by simp⟩
  simp only [Set.mem_ofPred_eq] at hP ⊢
  rw [← map_pow, hP, map_one]

lemma w059386 (bp : w118625) (pt : w504818) (w785716 : w169252) {K : Type} [Field K]
    [NumberField K] (G : w873680 (𝓞 K)) [IsCommMonObj G.X] (hG : w086029 G.X)
    (w423081 : ∀ (κ : Type) [Field κ] (e : 𝓞 K →+* κ), Surjective e →
      w240320 (v288993 e G))
    (n : ℕ) (hn : 0 < n) (Ω : Type) [Field Ω] (q : Spec (.of Ω) ⟶ Spec (.of (𝓞 K))) :
    {P : Over.mk q ⟶ G.X | P ^ n = 1}.Finite := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : 𝓞 K →+* Ω, Spec.map (CommRingCat.ofHom ψ) = q :=
    ⟨(Spec.preimage q).hom, by simp⟩
  by_cases h0 : RingHom.ker ψ = ⊥
  · have hψ : Injective ψ := (RingHom.injective_iff_ker_eq_bot ψ).mpr h0
    refine w250152 bp G K (algebraMap (𝓞 K) K) n ?_ Ω ψ (IsFractionRing.lift hψ)
      (RingHom.ext fun x => IsFractionRing.lift_algebraMap hψ x)
    exact pt K _ n (w358658 _ G hG) (by exact_mod_cast hn.ne')
  · have hmax : (RingHom.ker ψ).IsMaximal := (RingHom.ker_isPrime ψ).isMaximal h0
    let := Ideal.Quotient.field (RingHom.ker ψ)
    let e := Ideal.Quotient.mk (RingHom.ker ψ)
    refine w250152 bp G (𝓞 K ⧸ RingHom.ker ψ) e n ?_ Ω ψ
      (Ideal.Quotient.lift _ ψ fun a ha => (RingHom.mem_ker).mp ha)
      (Ideal.Quotient.lift_comp_mk (RingHom.ker ψ) ψ _)
    exact w785716 _ _ n (w358658 _ G hG) (w423081 _ e Ideal.Quotient.mk_surjective)
      hn.ne'

end w118317

open w118317 in
theorem w118317 : w016321 := by
  intro bp pt w785716 lc qp K _ _ A 𝒩 ⟨law, w451795, w423081⟩
  obtain ⟨hcomm, hgen⟩ := lc K (𝓞 K) A 𝒩 law (IsFractionRing.injective (𝓞 K) K) w451795
  have hft : w086029 (Over.mk 𝒩.hom) := by
    have := 𝒩.smooth
    have := 𝒩.w004176
    exact ⟨inferInstanceAs (LocallyOfFiniteType 𝒩.hom), inferInstanceAs (QuasiCompact 𝒩.hom)⟩
  refine ⟨?_, fun n hn => ⟨(𝟙 (Over.mk 𝒩.hom) ^ n).left, ?_, Over.w _, hgen n⟩⟩
  · have h : (η[Over.mk 𝒩.hom]).left ≫ 𝒩.hom = 𝟙 _ := Over.w η[Over.mk 𝒩.hom]
    have : AlgebraicGeometry.Surjective ((η[Over.mk 𝒩.hom]).left ≫ 𝒩.hom) := by
      rw [h]; infer_instance
    exact AlgebraicGeometry.Surjective.of_comp (η[Over.mk 𝒩.hom]).left 𝒩.hom
  · set f := 𝟙 (Over.mk 𝒩.hom) ^ n
    have hfl : f.left ≫ 𝒩.hom = 𝒩.hom := Over.w f
    refine qp _ _ f.left ?_ ?_
    · have : LocallyOfFiniteType (f.left ≫ 𝒩.hom) := by rw [hfl]; exact hft.1
      exact locallyOfFiniteType_of_comp f.left 𝒩.hom
    intro Ω _ Q
    have hT := w059386 bp pt w785716 (Grp.mk (Over.mk 𝒩.hom)) hft w423081 n hn Ω (Q ≫ 𝒩.hom)
    by_cases w713276 : {P | P ≫ f.left = Q}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp w713276]; exact Set.finite_empty
    obtain ⟨P₀, hP₀ : P₀ ≫ f.left = Q⟩ := w713276
    have w257393 : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q → P ≫ 𝒩.hom = Q ≫ 𝒩.hom :=
      fun P hP => by rw [← hP, Category.assoc, hfl]
    let w189535 : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q →
        (Over.mk (Q ≫ 𝒩.hom) ⟶ Over.mk 𝒩.hom) := fun P hP => Over.homMk P (w257393 P hP)
    have w462571 : ∀ P hP, w189535 P hP ^ n = Over.homMk Q rfl := by
      intro P hP
      calc w189535 P hP ^ n = (w189535 P hP ≫ 𝟙 _) ^ n := by rw [Category.comp_id]
        _ = w189535 P hP ≫ f := (MonObj.comp_pow _ _ _).symm
        _ = Over.homMk Q rfl := by ext; simpa [w189535] using hP
    have := hT.to_subtype
    refine Set.finite_coe_iff.mp (Finite.of_injective
      (fun P : {P | P ≫ f.left = Q} =>
        (⟨w189535 P.1 P.2 / w189535 P₀ hP₀, by
          simp only [Set.mem_ofPred_eq]; rw [div_pow, w462571 P.1 P.2, w462571 P₀ hP₀, div_self']⟩ :
          {R : Over.mk (Q ≫ 𝒩.hom) ⟶ (Grp.mk (Over.mk 𝒩.hom)).X | R ^ n = 1})) ?_)
    intro a b hab
    have h := congrArg (fun R => (R.1 * w189535 P₀ hP₀).left) hab
    simp only [div_mul_cancel] at h
    exact Subtype.ext h

end w439130.w611278.w732448
