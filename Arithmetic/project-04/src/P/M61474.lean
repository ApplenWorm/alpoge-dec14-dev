module
public import Mathlib
public import P.M17540

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace w439130.V.w052580

@[reducible] noncomputable def w091610 {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] : Algebra k X.functionField :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  ((X.germToFunctionField ⊤).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra

private theorem w489382 (A : Type) [CommRing A] [IsDomain A] {σ : Type}
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (t : A) (ht : t ∈ 𝒜 1)
    (w846707 : t ≠ 0) : IsIntegral (Proj 𝒜) := by
  have hrel : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ (⊥ : HomogeneousIdeal 𝒜) := by
    intro h
    apply w846707
    have : t ∈ HomogeneousIdeal.irrelevant 𝒜 := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne 𝒜 ht one_ne_zero]
    have h2 : t ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal := h this
    simpa using h2
  have hprime : (⊥ : HomogeneousIdeal 𝒜).toIdeal.IsPrime := by
    simpa using (Ideal.isPrime_bot : (⊥ : Ideal A).IsPrime)
  let η : ProjectiveSpectrum 𝒜 := ⟨⊥, hprime, hrel⟩
  have : IrreducibleSpace (Proj 𝒜) := by
    have hc : closure ({η} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
      refine Set.eq_univ_of_forall fun y => ?_
      rw [← ProjectiveSpectrum.le_iff_mem_closure]
      exact (ProjectiveSpectrum.as_ideal_le_as_ideal 𝒜 η y).mp bot_le
    have hi := (isIrreducible_singleton (x := η)).closure
    rw [hc] at hi
    exact (irreducibleSpace_def _).mpr hi
  have : ∀ x : Proj 𝒜, _root_.IsReduced ((Proj 𝒜).presheaf.stalk x) := fun x => by
    have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have e := (Proj.stalkIso 𝒜 x).commRingCatIsoToRingEquiv
    have : _root_.IsReduced
        (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal) :=
      isReduced_of_injective
        (algebraMap (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)
          (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
        (fun _ _ h => HomogeneousLocalization.val_injective _ h)
    exact isReduced_of_injective e.toRingHom e.injective
  have : IsReduced (Proj 𝒜) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private noncomputable def w310005 {k A K : Type} [Field k] [CommRing A] [Algebra k A] [Field K]
    [Algebra k K] (φ : A →ₐ[k] Polynomial K) : A →+* K :=
  (Polynomial.evalRingHom 1).comp φ.toRingHom

private theorem w302745 {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) (φ : A →ₐ[k] Polynomial K)
    (w795580 : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c) {d : ℕ} {a : A}
    (ha : a ∈ 𝒜 d) : φ a = Polynomial.monomial d (w310005 φ a) := by
  obtain ⟨c, hc⟩ := w795580 d a ha
  simp [w310005, hc]

private theorem w502177 {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) (φ : A →ₐ[k] Polynomial K)
    (hφ : Function.Injective φ) (w795580 : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) (ha0 : a ≠ 0) : w310005 φ a ≠ 0 := by
  intro h
  apply ha0
  apply hφ
  rw [w302745 𝒜 φ w795580 ha, h, map_zero, map_zero]

private noncomputable def w639221 {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (s : A) (hs : IsUnit (w310005 φ s)) : HomogeneousLocalization.Away 𝒜 s →+* K :=
  (IsLocalization.Away.lift s hs).comp
    (algebraMap (HomogeneousLocalization.Away 𝒜 s) (Localization.Away s))

private theorem w630579 {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (s : A) (hs : IsUnit (w310005 φ s))
    (c : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers s)) :
    w639221 𝒜 φ s hs (HomogeneousLocalization.mk c) =
      w310005 φ c.num / w310005 φ c.den := by
  simp only [w639221, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  rw [IsLocalization.Away.lift, IsLocalization.lift_mk']
  simp [div_eq_mul_inv]
  exact Or.inl rfl

private theorem w239619 {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (hφ : Function.Injective φ) (w795580 : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    (s : A) (hs : IsUnit (w310005 φ s)) : Function.Injective (w639221 𝒜 φ s hs) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
  rw [w630579, div_eq_zero_iff] at hz
  have hden : w310005 φ c.den ≠ 0 := by
    obtain ⟨n, hn⟩ := c.den_mem
    rw [← hn, map_pow]
    exact pow_ne_zero _ hs.ne_zero
  have hnum : (c.num : A) = 0 := by
    apply hφ
    rw [w302745 𝒜 φ w795580 c.num.2, hz.resolve_right hden, map_zero, map_zero]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, hnum, Localization.mk_zero, HomogeneousLocalization.val_zero]

private theorem w507980 (A : Type) [CommRing A] {σ : Type} [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (s : A) {m : ℕ} (w387345 : s ∈ 𝒜 m)
    (hm : 0 < m) (a : 𝒜 0) :
    (Proj 𝒜).presheaf.map (homOfLE le_top : Proj.basicOpen 𝒜 s ⟶ ⊤).op
        ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a)) =
      Proj.awayToSection 𝒜 s
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s) a) := by
  have h1 : (Proj.awayι 𝒜 s w387345 hm).appTop
      ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a)) =
        (Scheme.ΓSpecIso _).inv (HomogeneousLocalization.fromZeroRingHom 𝒜 _ a) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Proj.awayι_toSpecZero,
      ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have h2 : ∀ w, (Proj.basicOpenToSpec 𝒜 s).appTop ((Proj.awayι 𝒜 s w387345 hm).appTop w) =
      (Proj.basicOpen 𝒜 s).ι.appTop w := by
    intro w
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Proj.basicOpenIsoSpec_inv_ι,
      ← Category.assoc, ← Proj.basicOpenIsoSpec_hom 𝒜 s w387345 hm, Iso.hom_inv_id,
      Category.id_comp]
  have h3 : ∀ z, (Proj.basicOpenToSpec 𝒜 s).appTop ((Scheme.ΓSpecIso _).inv z) =
      (Proj.basicOpen 𝒜 s).topIso.inv (Proj.awayToSection 𝒜 s z) := by
    intro z
    rw [← CommRingCat.comp_apply, Scheme.Hom.appTop, Proj.basicOpenToSpec_app_top]
    simp
    rfl
  have key := h2 ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a))
  rw [h1, h3] at key
  have w362322 := congrArg (Proj.basicOpen 𝒜 s).topIso.hom key
  rw [Iso.inv_hom_id_apply] at w362322
  rw [w362322]
  change _ = ((Proj 𝒜).presheaf.map
    (homOfLE (x := (Proj.basicOpen 𝒜 s).ι ''ᵁ ⊤) le_top).op ≫
      (Proj 𝒜).presheaf.map (eqToHom (Proj.basicOpen 𝒜 s).ι_image_top.symm).op) _
  rw [← Functor.map_comp]
  rfl

private theorem w707345 (k A K : Type) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    [IsIntegral (Proj 𝒜)] (φ : A →ₐ[k] Polynomial K) (hφ : Function.Injective φ)
    (w795580 : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    (hgen : ∀ y : K, ∃ d, ∃ a ∈ 𝒜 d, ∃ s ∈ 𝒜 d, (φ s).coeff d ≠ 0 ∧
      y = (φ a).coeff d / (φ s).coeff d) :
    let := w091610
      (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))))
    Nonempty ((Proj 𝒜).functionField ≃ₐ[k] K) := by
  intro alg
  obtain ⟨x⟩ : Nonempty (Proj 𝒜) := inferInstance
  obtain ⟨a, ha, hax⟩ := SetLike.not_le_iff_exists.mp x.not_irrelevant_le
  obtain ⟨i, hi⟩ : ∃ i, GradedRing.proj 𝒜 i a ∉ x.asHomogeneousIdeal := by
    by_contra! h
    exact hax ((x.asHomogeneousIdeal.isHomogeneous.mem_iff).mpr h)
  have w802658 : i ≠ 0 := by
    rintro rfl
    rw [(HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha] at hi
    exact hi (zero_mem _)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w802658
  set s := GradedRing.proj 𝒜 (j + 1) a with w333378
  have w387345 : s ∈ 𝒜 (j + 1) := by
    rw [w333378, GradedRing.proj_apply]
    exact SetLike.coe_mem _
  have hs0 : s ≠ 0 := fun h => hi (h ▸ zero_mem _)
  have w905690 : IsUnit (w310005 φ s) := (w502177 𝒜 φ hφ w795580 w387345 hs0).isUnit
  have hxU : x ∈ Proj.basicOpen 𝒜 s := hi
  have : Nonempty (Proj.basicOpen 𝒜 s) := ⟨⟨x, hxU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen (Proj 𝒜) (Proj.basicOpen 𝒜 s)
    (Proj.isAffineOpen_basicOpen 𝒜 s w387345 (Nat.succ_pos j))
  let w094317 := Proj.basicOpenIsoAway 𝒜 s w387345 (Nat.succ_pos j)
  let ψ := w639221 𝒜 φ s w905690
  let g : Γ(Proj 𝒜, Proj.basicOpen 𝒜 s) →+* K := ψ.comp w094317.inv.hom
  have hg : Function.Injective g :=
    (w239619 𝒜 φ hφ w795580 s w905690).comp
      w094317.commRingCatIsoToRingEquiv.symm.injective
  have w233456 : ∀ z, g (w094317.hom z) = ψ z := fun z => by
    simp [g]
  let Φ : (Proj 𝒜).functionField →+* K := IsFractionRing.lift hg
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨d, a', ha', s', hs', w713276, rfl⟩ := hgen y
    have w323001 : (φ a').coeff d = w310005 φ a' := by
      rw [w302745 𝒜 φ w795580 ha', Polynomial.coeff_monomial_same]
    have w395293 : (φ s').coeff d = w310005 φ s' := by
      rw [w302745 𝒜 φ w795580 hs', Polynomial.coeff_monomial_same]
    have w597734 : w310005 φ s' ≠ 0 := w395293 ▸ w713276
    have w632446 : a' * s' ^ j ∈ 𝒜 (d • (j + 1)) := by
      have := SetLike.mul_mem_graded ha' (SetLike.pow_mem_graded j hs')
      convert this using 2
      simp only [smul_eq_mul]
      ring
    have w145499 : s' ^ (j + 1) ∈ 𝒜 (d • (j + 1)) := by
      have := SetLike.pow_mem_graded (j + 1) hs'
      convert this using 2
      simp only [smul_eq_mul]
      ring
    have hden : s ^ d ∈ 𝒜 (d • (j + 1)) := SetLike.pow_mem_graded d w387345
    let w617143 : HomogeneousLocalization.Away 𝒜 s :=
      HomogeneousLocalization.mk ⟨d • (j + 1), ⟨_, w632446⟩, ⟨_, hden⟩, ⟨d, rfl⟩⟩
    let w020316 : HomogeneousLocalization.Away 𝒜 s :=
      HomogeneousLocalization.mk ⟨d • (j + 1), ⟨_, w145499⟩, ⟨_, hden⟩, ⟨d, rfl⟩⟩
    refine ⟨algebraMap _ _ (w094317.hom w617143) / algebraMap _ _ (w094317.hom w020316), ?_⟩
    rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, w233456, w233456]
    simp only [ψ, w617143, w020316, w630579, map_mul, map_pow]
    rw [w323001, w395293]
    have := w905690.ne_zero
    field_simp
    ring
  have hcomm : ∀ r : k, Φ (algebraMap k (Proj 𝒜).functionField r) = algebraMap k K r := by
    intro r
    have h1 : algebraMap k (Proj 𝒜).functionField r =
        algebraMap Γ(Proj 𝒜, Proj.basicOpen 𝒜 s) _
          (w094317.hom (HomogeneousLocalization.fromZeroRingHom 𝒜 _ (algebraMap k (𝒜 0) r))) := by
      rw [Proj.basicOpenIsoAway_hom, ← w507980 A 𝒜 s w387345 (Nat.succ_pos j)]
      have : Nonempty (⊤ : (Proj 𝒜).Opens) := ⟨⟨x, trivial⟩⟩
      change (Proj 𝒜).germToFunctionField ⊤
          ((Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r)) = _
      have w083233 : (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r) =
            (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv (algebraMap k (𝒜 0) r) := by
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
        rfl
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, w083233]
      exact ((Proj 𝒜).presheaf.germ_res_apply _ _ _ _).symm
    rw [h1, IsFractionRing.lift_algebraMap, w233456]
    have hz : HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s)
        (algebraMap k (𝒜 0) r) =
          HomogeneousLocalization.mk ⟨0, algebraMap k (𝒜 0) r, 1, one_mem _⟩ := rfl
    rw [hz, w630579]
    simp [w310005]
  exact ⟨AlgEquiv.ofBijective { Φ with commutes' := hcomm } ⟨Φ.injective, hsurj⟩⟩


private noncomputable def w521700 {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : v827334 k K) : Subalgebra k (Polynomial K) :=
  Algebra.adjoin k (Set.range fun i => Polynomial.monomial 1 (Y.x i))

private noncomputable def w774826 {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : v827334 k K) (d : ℕ) : Submodule k (w521700 Y) :=
  Submodule.comap (w521700 Y).val.toLinearMap
    (LinearMap.range ((Polynomial.monomial d : K →ₗ[K] Polynomial K).restrictScalars k))

section w026481

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : v827334 k K)

private theorem w888778 (d : ℕ) (p : w521700 Y) :
    p ∈ w774826 Y d ↔ ∃ c : K, Polynomial.monomial d c = (p : Polynomial K) := Iff.rfl

private theorem w467613 : (Polynomial.X : Polynomial K) ∈ w521700 Y := by
  have h : Polynomial.monomial 1 (Y.x 0) ∈ w521700 Y := Algebra.subset_adjoin ⟨0, rfl⟩
  rwa [Y.x_zero, Polynomial.monomial_one_one_eq_X] at h

private theorem w366849 {p : Polynomial K} (hp : p ∈ w521700 Y)
    (d : ℕ) : Polynomial.monomial d (p.coeff d) ∈ w521700 Y := by
  induction hp using Algebra.adjoin_induction generalizing d with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    · simp
  | algebraMap c =>
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs with h
    · subst h
      simpa [Polynomial.algebraMap_apply] using (w521700 Y).algebraMap_mem c
    · simp
  | add p q _ _ hp hq =>
    rw [Polynomial.coeff_add, map_add]
    exact add_mem (hp d) (hq d)
  | mul p q _ _ hp hq =>
    rw [Polynomial.coeff_mul, map_sum]
    refine sum_mem fun x hx => ?_
    obtain ⟨i, j⟩ := x
    have hx' : i + j = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    subst hx'
    rw [← Polynomial.monomial_mul_monomial]
    exact mul_mem (hp i) (hq j)

private theorem w783431 {p : Polynomial K} (hp : p ∈ w521700 Y) :
    p.coeff 0 ∈ (algebraMap k K).range := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Polynomial.coeff_monomial]
    simp
  | algebraMap c =>
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
    exact ⟨c, rfl⟩
  | add p q _ _ hp hq =>
    rw [Polynomial.coeff_add]
    exact add_mem hp hq
  | mul p q _ _ hp hq =>
    rw [Polynomial.mul_coeff_zero]
    exact mul_mem hp hq

private theorem w300062 {r : K}
    (hr : r ∈ Algebra.adjoin k (Set.range Y.x)) :
    ∃ D, Polynomial.monomial D r ∈ w521700 Y := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  | algebraMap c =>
    refine ⟨0, ?_⟩
    have := (w521700 Y).algebraMap_mem c
    rwa [Polynomial.algebraMap_apply, ← Polynomial.monomial_zero_left] at this
  | add p q _ _ hp hq =>
    obtain ⟨D₁, h₁⟩ := hp
    obtain ⟨D₂, h₂⟩ := hq
    refine ⟨D₁ + D₂, ?_⟩
    rw [map_add]
    refine add_mem ?_ ?_
    · rw [← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₁ (pow_mem (w467613 Y) _)
    · rw [add_comm, ← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₂ (pow_mem (w467613 Y) _)
  | mul p q _ _ hp hq =>
    obtain ⟨D₁, h₁⟩ := hp
    obtain ⟨D₂, h₂⟩ := hq
    exact ⟨D₁ + D₂, by rw [← Polynomial.monomial_mul_monomial]; exact mul_mem h₁ h₂⟩

private instance w914544 : SetLike.GradedMonoid (w774826 Y) where
  one_mem := ⟨1, by simp⟩
  mul_mem := by
    rintro m n p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    change _ = (p : Polynomial K) * (q : Polynomial K)
    have ha' : Polynomial.monomial m a = (p : Polynomial K) := ha
    have hb' : Polynomial.monomial n b = (q : Polynomial K) := hb
    simp only [LinearMap.restrictScalars_apply]
    rw [← ha', ← hb', Polynomial.monomial_mul_monomial]

private theorem w197674 {n : ℕ} {p : w521700 Y}
    (hp : p ∈ w774826 Y n) {i : ℕ} (hi : i ≠ n) : (p : Polynomial K).coeff i = 0 := by
  obtain ⟨c, hc⟩ := hp
  have hc' : Polynomial.monomial n c = (p : Polynomial K) := hc
  rw [← hc', Polynomial.coeff_monomial]
  simp [Ne.symm hi]

private theorem w142009 : iSupIndep (w774826 Y) := by
  intro n
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have w441061 : (⨆ (j : ℕ) (_ : j ≠ n), w774826 Y j) ≤
      LinearMap.ker ((Polynomial.lcoeff K n).restrictScalars k ∘ₗ (w521700 Y).val.toLinearMap) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    simpa [LinearMap.mem_ker] using w197674 Y hx (Ne.symm hj)
  have hpn : (p : Polynomial K).coeff n = 0 := by
    simpa [LinearMap.mem_ker] using w441061 hp'
  have hp0 : (p : Polynomial K) = 0 := by
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simpa using hpn
    · simpa using w197674 Y hp hi
  exact Subtype.ext (by simpa using hp0)

private theorem w823433 : (⨆ n : ℕ, w774826 Y n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun p => ?_
  have hsum : p = ∑ i ∈ (p : Polynomial K).support,
      (⟨Polynomial.monomial i ((p : Polynomial K).coeff i),
        w366849 Y p.2 i⟩ : w521700 Y) :=
    Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Polynomial.as_sum_support _)
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩

private theorem w769364 : DirectSum.IsInternal (w774826 Y) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (w774826 Y)).2
    ⟨w142009 Y, w823433 Y⟩

private noncomputable instance w684567 : GradedAlgebra (w774826 Y) where
  __ := w914544 Y
  decompose' := (Equiv.ofBijective _ (w769364 Y)).symm
  left_inv := (Equiv.ofBijective _ (w769364 Y)).apply_symm_apply
  right_inv := (Equiv.ofBijective _ (w769364 Y)).symm_apply_apply

end w026481

private theorem w794709 (k K : Type) [Field k] [Field K] [Algebra k K]
    (Y : v827334 k K) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A) (𝒜 : ℕ → Submodule k A)
      (_ : GradedAlgebra 𝒜), Algebra.FiniteType (𝒜 0) A ∧
      Function.Bijective (algebraMap k (𝒜 0)) ∧ (∃ t ∈ 𝒜 1, t ≠ 0) ∧
      ∃ φ : A →ₐ[k] Polynomial K, Function.Injective φ ∧
        (∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c) ∧
        ∀ y : K, ∃ d, ∃ a ∈ 𝒜 d, ∃ s ∈ 𝒜 d, (φ s).coeff d ≠ 0 ∧
          y = (φ a).coeff d / (φ s).coeff d := by
  classical
  have hcoe : ∀ c : k, ((algebraMap k (w774826 Y 0) c : w521700 Y) : Polynomial K) =
      Polynomial.C (algebraMap k K c) := fun c => rfl
  have hfg : (w521700 Y).FG := ⟨Finset.univ.image fun i => Polynomial.monomial 1 (Y.x i), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have hft : Algebra.FiniteType k (w521700 Y) := (Subalgebra.fg_iff_finiteType _).mp hfg
  have w125541 : IsScalarTower k (w774826 Y 0) (w521700 Y) :=
    IsScalarTower.of_algebraMap_eq fun c => rfl
  have hX1 : (⟨Polynomial.X, w467613 Y⟩ : w521700 Y) ∈ w774826 Y 1 :=
    ⟨1, by simp [Polynomial.monomial_one_one_eq_X]⟩
  refine ⟨w521700 Y, inferInstance, inferInstance, inferInstance, w774826 Y,
    w684567 Y, ?_, ⟨fun a b h => (algebraMap k K).injective (Polynomial.C_injective (by
      rw [← hcoe, ← hcoe, h])), ?_⟩,
    ⟨⟨Polynomial.X, w467613 Y⟩, hX1, fun h => Polynomial.X_ne_zero (congrArg Subtype.val h)⟩,
    (w521700 Y).val, Subtype.val_injective, ?_, ?_⟩
  · exact Algebra.FiniteType.of_restrictScalars_finiteType k (w774826 Y 0) (w521700 Y)
  · rintro ⟨p, c, hc⟩
    have hc' : Polynomial.monomial 0 c = (p : Polynomial K) := hc
    have h0 : (p : Polynomial K).coeff 0 ∈ (algebraMap k K).range :=
      w783431 Y p.2
    obtain ⟨c₀, hc₀⟩ := h0
    refine ⟨c₀, Subtype.ext (Subtype.ext ?_)⟩
    rw [← hc'] at hc₀ ⊢
    simp only [Polynomial.coeff_monomial] at hc₀
    simp only [ite_true] at hc₀
    rw [hcoe, hc₀, Polynomial.monomial_zero_left]
  · rintro d a ⟨c, hc⟩
    exact ⟨c, (hc : Polynomial.monomial d c = (a : Polynomial K)).symm⟩
  · intro y
    have hy : y ∈ IntermediateField.adjoin k (Set.range Y.x) := by
      rw [Y.w501751]
      trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
    by_cases hs0 : s = 0
    · refine ⟨0, 0, zero_mem _, 1, SetLike.one_mem_graded (w774826 Y), ?_, ?_⟩
      · simp
      · simp [hs0]
    obtain ⟨D₁, h₁⟩ := w300062 Y hr
    obtain ⟨D₂, h₂⟩ := w300062 Y hs
    have h₁' : Polynomial.monomial (D₁ + D₂) r ∈ w521700 Y := by
      rw [← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₁ (pow_mem (w467613 Y) _)
    have h₂' : Polynomial.monomial (D₁ + D₂) s ∈ w521700 Y := by
      rw [add_comm, ← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₂ (pow_mem (w467613 Y) _)
    refine ⟨D₁ + D₂, ⟨_, h₁'⟩, ⟨r, rfl⟩, ⟨_, h₂'⟩, ⟨s, rfl⟩, ?_, ?_⟩
    · simpa using hs0
    · simp


theorem w473011 (k K : Type) [Field k] [Field K] [Algebra k K]
    (Y : v827334 k K) :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)) (_ : IsIntegral X), IsProper f ∧
      letI := w091610 f; Nonempty (X.functionField ≃ₐ[k] K) := by
  obtain ⟨A, _, _, _, 𝒜, _, hft, h0, ⟨t, ht, w846707⟩, φ, hφ, w795580, hgen⟩ :=
    w794709 k K Y
  have := w489382 A 𝒜 t ht w846707
  let e : k ≃+* 𝒜 0 := RingEquiv.ofBijective (algebraMap k (𝒜 0)) h0
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) := by
    have : CommRingCat.ofHom (algebraMap k (𝒜 0)) = e.toCommRingCatIso.hom := rfl
    rw [this]
    infer_instance
  exact ⟨Proj 𝒜, Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))),
    inferInstance, inferInstance, w707345 k A K 𝒜 φ hφ w795580 hgen⟩

end w439130.V.w052580
