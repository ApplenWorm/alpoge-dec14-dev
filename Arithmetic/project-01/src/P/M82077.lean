module
public import P.M19866

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {h' h : R}

private abbrev w953892 (hle : v108557 K h' ≤ v108557 K h) : Algebra (v108557 K h') (v108557 K h) :=
  (Subalgebra.inclusion hle).toRingHom.toAlgebra

private theorem w407581 (hle : v108557 K h' ≤ v108557 K h)
    [IsLocalization.Away h (v108557 K h)] :
    letI := w953892 hle
    IsLocalization.Away (algebraMap R (v108557 K h') h) (v108557 K h) := by
  let := w953892 hle
  have hR (r : R) : algebraMap (v108557 K h') (v108557 K h) (algebraMap R _ r) = algebraMap R _ r := rfl
  refine ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa [hR] using (IsLocalization.Away.algebraMap_isUnit (S := v108557 K h) h).pow n
  · obtain ⟨⟨r, _, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨⟨algebraMap R _ r, _, n, rfl⟩, by simpa [hR] using hz⟩
  · simp [Subalgebra.inclusion_injective hle hab]

private theorem w570469 {A B ι ν : Type} [CommRing A] [CommRing B] [Algebra A K] [Algebra B K]
    {g : ℕ} {y : ι → K} (P : w126505 A ν g y) (P' : w126505 B ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.w526046 = P.w526046)
    (w573381 : P'.volume = P.volume) (E : Fin g → ν) (j : Fin g) (v : K) :
    P'.field E j v = P.field E j v := by
  simp [w126505.field, w126505.w810337, hd, hc, w573381]

theorem w381539 : w022830 := by
  intro hA hC hP hR hF hN hW hV R K _ _ _ g F i E h hh hdvd
  obtain ⟨hloc, hsub⟩ := hA R K F.injective h hh
  have hle := hsub _ (dvd_of_mul_right_dvd hdvd)
  let := w953892 hle
  have : IsScalarTower (v108557 K (F.den i)) (v108557 K h) K := .of_algebraMap_eq fun _ => rfl
  have := w407581 hle
  set M := Submonoid.powers (algebraMap R (v108557 K (F.den i)) h)
  obtain ⟨P, hd, hc, w573381, hm, hf⟩ :=
    hP (v108557 K (F.den i)) (v108557 K h) K _ _ M g F.coord (F.w382116 i)
  obtain ⟨l, hl, hs⟩ :=
    hF (v108557 K (F.den i)) (v108557 K h) K _ _ M F.coord _ (F.form i) (F.w232816 i)
  have hl' (f : F.w042895) (t : K) (ht ht') :
      l f ⟨t, ht'⟩ = algebraMap (v108557 K (F.den i)) (v108557 K h) (F.form i f ⟨t, ht⟩) := by
    obtain ⟨_, e⟩ := hl f t ht
    exact e
  have hunit : IsUnit (algebraMap R (v108557 K h) h) := IsLocalization.Away.algebraMap_isUnit h
  have := F.w778950 i
  have : Algebra.FormallySmooth (v108557 K (F.den i)) (v108557 K h) := .of_isLocalization M
  refine ⟨{
    base := E
    w382116 := P
    deriv_eq := fun j f => (hd j f).trans (F.w880853 i j f)
    w877620 := hc.trans (F.w692627 i)
    w294797 := w573381.trans (F.w488174 i)
    w414413 := fun E => by rw [hm, F.w532347]; rfl
    w401934 := by
      rw [hm, F.w532347]
      exact (isUnit_of_dvd_unit (map_dvd _ (dvd_of_mul_left_dvd hdvd)) hunit :)
    injective := Subtype.val_injective
    smooth := fun c => (hC (v108557 K (F.den i)) (v108557 K h) K _ M F.coord).1 c (F.smooth i c)
    faithful := fun c => hf c (F.faithful i c)
    w582376 := (hR (v108557 K (F.den i)) (v108557 K h) K _ M F.coord).2 (F.w582376 i)
    w018069 := fun T _ _ q m hm => by
      let : Algebra (v108557 K (F.den i)) T :=
        ((algebraMap (v108557 K h) T).comp (algebraMap (v108557 K (F.den i)) (v108557 K h))).toAlgebra
      rw [w688765, (hR (v108557 K (F.den i)) (v108557 K h) K _ M F.coord).1, w688765,
        Ideal.map_map]
      convert hV _ T _ _ q m (F.w018069 i T q m hm) using 2
      exact RingHom.ext (map_map _ _)
    rank_le := hN (v108557 K (F.den i)) (v108557 K h) K _ M F.coord _ _ Subtype.val_injective
      Subtype.val_injective (F.finrank_eq i)
    form := l
    w581860 := fun f γ => by rw [hl' f _ (w378628 _ _ _), F.w581860]; rfl
    w232816 := hs
    independent := fun A _ x hb => by
      obtain ⟨β, hβ⟩ := F.independent i A (x.comp (algebraMap _ _)) hb
      refine ⟨β, ?_⟩
      convert hβ using 3 with b f
      simp only [RingHom.comp_apply, w570469 _ _ hd hc w573381]
      rw [← hl']
    exists_point := fun A _ x => by
      obtain ⟨e, he⟩ := F.exists_point i A (x.comp (algebraMap _ _))
      exact (hC (v108557 K (F.den i)) (v108557 K h) K _ M F.coord).2.2 A F.origin x e he
    w388459 := .comp ℤ (v108557 K (F.den i)) (v108557 K h)
    w778950 := .of_isLocalization (Submonoid.powers h)
    w802952 := fun f => (hW (v108557 K (F.den i)) (v108557 K h) _ M _ _ (F.w802952 i f)).some }, rfl⟩

end w439130.w611278.w141474
