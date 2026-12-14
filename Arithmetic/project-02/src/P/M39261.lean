import P.M14448
import P.M72380

noncomputable section
namespace w439130.w893729.w052580.w297497
open CategoryTheory AlgebraicGeometry w285463 Limits
open scoped TensorProduct

section
variable {A k B : Type} [CommRing A] [CommRing k] [CommRing B] [Algebra A k] [Algebra A B]

theorem v940944 : IsPullback (spec (Algebra.TensorProduct.includeRight : B →ₐ[A] k ⊗[A] B).toRingHom)
    (spec (algebraMap k (k ⊗[A] B))) (spec (algebraMap A B)) (spec (algebraMap A k)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A k B)).flip

theorem w189907 {𝒳 Z : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)} {i : Z ⟶ 𝒳} {g : Z ⟶ Spec (.of k)}
    (h : IsPullback i g f (spec (algebraMap A k))) (a : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion a]
    (ha : a ≫ f = spec (algebraMap A B)) : ∃ j : Spec (.of (k ⊗[A] B)) ⟶ Z, IsOpenImmersion j ∧
      j ≫ g = spec (algebraMap k _) ∧ ∀ z p, a p = i z → ∃ q, j q = z := by
  have sq := v940944 (A := A) (k := k) (B := B)
  let j := h.lift (spec (Algebra.TensorProduct.includeRight : B →ₐ[A] k ⊗[A] B).toRingHom ≫ a) _
    (by rw [Category.assoc, ha]; exact sq.w)
  have h1 : j ≫ g = _ := h.lift_snd _ _ _
  have h2 : IsPullback _ j a i := IsPullback.of_bot (by rw [h1, ha]; exact sq) (h.lift_fst _ _ _).symm h
  exact ⟨j, MorphismProperty.of_isPullback (P := @IsOpenImmersion) h2 ‹_›, h1, fun z p e =>
    (Scheme.exists_preimage_of_isPullback h2 p z e).imp fun _ h => h.2⟩

theorem w087745 {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (h : ∀ (B : Type) [CommRing B] [Algebra A B]
    (a : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion a], a ≫ f = spec (algebraMap A B) → ∀ (K : Type) [Field K] [Algebra A K],
      _root_.IsReduced (K ⊗[A] B)) : GeometricallyReduced f := by
  refine ⟨geometrically_iff_of_commRing.mpr fun K _ _ Z i g w512847 => ?_⟩
  have : ∀ z : Z, _root_.IsReduced (Z.presheaf.stalk z) := fun z => by
    obtain ⟨B, a, _, p, hp⟩ := 𝒳.exists_Spec_apply_eq (i z)
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ f)
    algebraize [φ.hom]
    obtain ⟨j, _, -, hj⟩ := w189907 (B := B) w512847 a hφ.symm
    obtain ⟨q, rfl⟩ := hj z p hp
    have := h B a hφ.symm K
    exact isReduced_of_injective (j.stalkMap q).hom (ConcreteCategory.bijective_of_isIso (j.stalkMap q)).1
  exact isReduced_of_isReduced_stalk Z

theorem w548254 {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] [_root_.IsReduced A] (v : A →+* B)
    (w573381 : v.Etale) : _root_.IsReduced B := by
  have : Etale (spec v) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr w573381
  have := w087745 (spec v) fun C _ _ a _ ha K _ _ => by
    have : Etale (spec (algebraMap A C)) := ha ▸ inferInstance
    have : Algebra.Etale A C := RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp this)
    exact Algebra.FormallyUnramified.isReduced_of_field K _
  exact (affine_isReduced_iff (.of B)).mp (GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (spec v))

end

theorem w687848 {R : Type} [CommRing R] {X Y : Scheme.{0}} (u : Y ⟶ X) [Etale u] (j : Spec (.of R) ⟶ X)
    [IsOpenImmersion j] (z : Y) (p : Spec (.of R)) (h : u z = j p) : ∃ (B : Type) (_ : CommRing B)
      (w : Spec (.of B) ⟶ Y) (_ : IsOpenImmersion w) (u' : R →+* B) (q : Spec (.of B)), u'.Etale ∧ w q = z ∧
        q.asIdeal.comap u' = p.asIdeal ∧ spec u' ≫ j = w ≫ u := by
  obtain ⟨y, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback z p h
  obtain ⟨B, a, _, q, rfl⟩ := (pullback u j).exists_Spec_apply_eq y
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ pullback.snd u j)
  have : Etale (Spec.map φ) := hφ ▸ inferInstance
  refine ⟨B, inferInstance, a ≫ pullback.fst u j, inferInstance, φ.hom, q,
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp this, h1, ?_, ?_⟩
  · rw [← h2, ← Scheme.Hom.comp_apply, ← hφ]
    rfl
  · change Spec.map φ ≫ j = _
    rw [hφ, Category.assoc, Category.assoc, pullback.condition]

theorem w526668 {X Y : Scheme.{0}} (g : X ⟶ Y) [LocallyOfFinitePresentation g] : Smooth (g.smoothLocus.ι ≫ g) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  simp

def w113691 {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (q : Ideal R) {n : ℕ} (φ : MvPolynomial (Fin n) k)
    (G : Fin 2 → MvPolynomial (Fin n) k) : Prop := ∃ (B : Type) (_ : CommRing B) (u : R →+* B)
  (v : (MvPolynomial (Fin n) k ⧸ Ideal.span {φ}) →+* B) (q' : Ideal B), u.Etale ∧ v.Etale ∧
    u.comp (algebraMap k R) = v.comp (algebraMap k _) ∧ q'.IsPrime ∧ q'.comap u = q ∧
      ∀ j, v (Ideal.Quotient.mk _ (G j)) ∈ q'

def v088177 (k : Type) {R : Type} [CommRing k] [CommRing R] [Algebra k R] (q : Ideal R) : Prop :=
  (∃ n, w113691 q (0 : MvPolynomial (Fin n) k) 0) ∨ w113691 q (.X 0 * .X 1 - .C (0 : k)) .X

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

theorem v022429 {X : Scheme.{0}} (g : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation g] (j : Spec (.of R) ⟶ X)
    [IsOpenImmersion j] (hj : j ≫ g = spec (algebraMap k R)) (p : Spec (.of R))
    (h : (g.stalkMap (j p)).hom.FormallySmooth ∨ v599059 g (j p) 0) : v088177 k p.asIdeal := by
  have comp : ∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C),
      spec (b.comp a) = spec b ≫ spec a := fun a b => by rw [spec, CommRingCat.ofHom_comp, Spec.map_comp]
  rcases h with h | ⟨Y, u, v, z, _, _, huv, hz, hX⟩
  · obtain ⟨B, _, w, _, u, q, h1, -, h3, h4⟩ := w687848 g.smoothLocus.ι j ⟨j p, h⟩ p rfl
    have := w526668 g
    have : Smooth (spec (u.comp (algebraMap k R))) := by
      rw [comp, ← hj, ← Category.assoc, h4, Category.assoc]
      infer_instance
    have hs : (u.comp (algebraMap k R)).Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp this
    algebraize [u.comp (algebraMap k R)]
    have hq : Ideal.IsPrime (α := B) q.asIdeal := q.isPrime
    obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (S := B)
      (p := q.asIdeal)
    let e := (Ideal.quotEquivOfEq (Ideal.span_singleton_zero (α := MvPolynomial (Fin n) k))).trans
      (RingEquiv.quotientBot _)
    have hd : Disjoint (Submonoid.powers f : Set B) q.asIdeal := (Ideal.disjoint_powers_iff_notMem f hq.isRadical).mpr hf
    refine .inl ⟨n, Localization.Away f, inferInstance, (algebraMap B _).comp u, (algebraMap _ _).comp e.toRingHom,
      Ideal.map (algebraMap B _) q.asIdeal, RingHom.Etale.stableUnderComposition _ _ h1
        (RingHom.etale_algebraMap.mpr inferInstance), RingHom.Etale.stableUnderComposition _ _
        (.of_bijective e.bijective) (RingHom.etale_algebraMap.mpr inferInstance), RingHom.ext fun c => ?_,
      IsLocalization.isPrime_of_isPrime_disjoint _ _ _ hq hd, ?_, fun j => by simp⟩
    · exact IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) k) (Localization.Away f) c
    · rw [← Ideal.comap_comap, ← h3]
      exact congrArg _ (IsLocalization.under_map_of_isPrime_disjoint _ _ hq hd)
  · obtain ⟨B, _, w, _, u', q, h1, rfl, h3, h4⟩ := w687848 u j z p hz
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (w ≫ v)
    have : Etale (Spec.map φ) := hφ ▸ inferInstance
    have key : spec (u'.comp (algebraMap k R)) = spec (φ.hom.comp (algebraMap k _)) := by
      rw [comp, comp, ← hj, ← Category.assoc, h4, Category.assoc, huv, ← Category.assoc, ← hφ]
      rfl
    refine .inr ⟨B, inferInstance, u', φ.hom, q.asIdeal, h1, (HasRingHomProperty.Spec_iff (P := @Etale)).mp this,
      congrArg CommRingCat.Hom.hom (Spec.map_injective key), q.isPrime, h3, fun j => ?_⟩
    have := hX j
    rw [← Scheme.Hom.comp_apply, ← hφ] at this
    exact this

theorem w854787 (h : ∀ q : Ideal R, q.IsPrime → v088177 k q) : _root_.IsReduced R := by
  have key : ∀ (q : Ideal R) n (φ : MvPolynomial (Fin n) k) G, (Ideal.span {φ}).IsRadical → w113691 q φ G →
      ∀ a, IsNilpotent a → ∃ s ∉ q, s * a = 0 := by
    rintro _ n φ G hφ ⟨B, _, u, v, q, hu, w573381, -, hq, rfl, -⟩ a ha
    have := (Ideal.isRadical_iff_quotient_reduced _).mp hφ
    have := w548254 v w573381
    algebraize [u]
    exact w614923.w430614 ⊥ q a 1 hq.one_notMem (by rw [(ha.map (algebraMap R B)).eq_zero]; simp)
  refine ⟨fun a ha => eq_zero_of_localization a fun q hq => ?_⟩
  obtain ⟨s, h1, h2⟩ : ∃ s ∉ q, s * a = 0 := by
    rcases h q hq.isPrime with ⟨n, h⟩ | h
    · exact key q _ _ _ (by rw [Ideal.span_singleton_zero]; exact Ideal.isRadical_bot) h a ha
    · refine key q _ _ _ ?_ h a ha
      rintro p ⟨n, hn⟩
      rw [map_zero, sub_zero, Ideal.mem_span_singleton] at hn ⊢
      obtain ⟨r, rfl⟩ := MvPolynomial.X_prime.dvd_of_dvd_pow ((dvd_mul_right _ _).trans hn)
      refine mul_dvd_mul_left _ ((MvPolynomial.X_prime.dvd_or_dvd (MvPolynomial.X_prime.dvd_of_dvd_pow
        ((dvd_mul_left _ _).trans hn))).resolve_left ?_)
      simp
  exact (IsLocalization.map_eq_zero_iff q.primeCompl _ a).mpr ⟨⟨s, h1⟩, h2⟩

theorem v931964 [Nontrivial R] {n : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension n k R]
    (h : SmoothOfRelativeDimension 1 (spec (algebraMap k R))) : n = 1 := by
  obtain ⟨s, h1, h2⟩ := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mp h
  obtain ⟨t, ht, hn⟩ : ∃ t ∈ (s : Set R), ¬ IsNilpotent t := by
    by_contra! H
    exact not_isNilpotent_one ((Ideal.span_le (I := nilradical R)).mpr H (h1.ge trivial))
  have : Nontrivial (Localization.Away t) := not_subsingleton_iff_nontrivial.mp fun h0 =>
    hn ((IsLocalization.subsingleton_iff (M := .powers t)).mp h0)
  have a : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away t) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mp (h2 t ht)
  have := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := Localization.Away t) t
  have b := Algebra.IsStandardSmoothOfRelativeDimension.trans n 0 k R (Localization.Away t)
  simpa using b.rank_kaehlerDifferential.symm.trans a.rank_kaehlerDifferential

end w439130.w893729.w052580.w297497
