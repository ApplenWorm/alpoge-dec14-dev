import P.M72058
import P.M11787

noncomputable section

open CategoryTheory AlgebraicGeometry w439130.V.w052580 MvPolynomial

namespace w439130.w772194.v795747.w403019

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w799134 (A : Subalgebra k K) :
    w029298 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) := by
  intro q
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ _).mp ?_
  intro a ha
  have h0 : (A.val a : K) = 0 := by
    by_contra h
    exact ha (isUnit_iff_ne_zero.mpr h)
  have : a = 0 := Subtype.ext h0
  rw [this]
  exact q.asIdeal.zero_mem

theorem w734520 (A : Subalgebra k K) (q : Spec (CommRingCat.of A)) (a : A) :
    w430987 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (w799134 A) q
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = (a : K) := by
  have h1 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (w799134 A q)).hom
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      (Spec (CommRingCat.of A)).presheaf.germ ⊤
        ((Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (w797221 K)) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes
      (Spec (CommRingCat.of A)).presheaf (U := ⊤) trivial (w799134 A q)) _
  have h2 := Scheme.Hom.germ_stalkMap_apply (Spec.map (CommRingCat.ofHom A.val.toRingHom)) ⊤
    (w797221 K) trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
  have h3 : (Spec.map (CommRingCat.ofHom A.val.toRingHom)).app ⊤
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (A.val a) :=
    (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom A.val.toRingHom)) a).symm
  have h4 := ConcreteCategory.congr_hom
    (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of K) (x := w797221 K)) (A.val a)
  simp only [w430987, RingHom.comp_apply, CommRingCat.hom_comp]
  rw [h1, h2, h3]
  erw [← h4, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  exact IsLocalization.lift_eq _ _

theorem w297943 {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : w029298 η)
    (U : X.Opens) (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    w430987 η hη x (X.presheaf.germ U x hx s) = w430987 η hη y (X.presheaf.germ U y hy s) := by
  have key : ∀ z (hz : z ∈ U), (X.presheaf.stalkSpecializes (hη z)).hom (X.presheaf.germ U z hz s)
      = X.presheaf.germ U (η.base (w797221 K)) ((hη z).mem_open U.isOpen hz) s := fun z hz =>
    ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hz (hη z)) s
  simp only [w430987, RingHom.comp_apply, CommRingCat.hom_comp, key]

theorem w395600 {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : w029298 η) (w018422 : w029298 η') (h : η' ≫ π = η)
    (V : X.Opens) (s : Γ(X, V)) (x' : X') (hx : π.base x' ∈ V) :
    w430987 η' w018422 x' (X'.presheaf.germ (π ⁻¹ᵁ V) x' hx (π.app V s)) =
      w430987 η hη (π.base x') (X.presheaf.germ V (π.base x') hx s) := by
  rw [← Scheme.Hom.germ_stalkMap_apply, w474146 π hη w018422 h]

theorem w736132 {σ : Type} (x : σ → K) (c : σ) {p : MvPolynomial σ k} {d : ℕ}
    (hp : p.IsHomogeneous d) : aeval (fun i => x i / x c) p = aeval x p / x c ^ d := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.sum_div, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : (m.sum fun _ e => e) = d := by
    have := hp (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← w795580]
  rfl

theorem w977267 (Y : v827334 k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k}
    {d : ℕ} (hp : p.IsHomogeneous d) : aeval Y.x p / Y.x c ^ d ∈ Y.w667821 c := by
  rw [← w736132 _ _ hp, v827334.w667821, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem w872289 {Y : v827334 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X} (hι : w634510 Y f η ι)
    (b : Fin (Y.M + 1)) : QuasiCompact (ι b) := by
  have hO : ∀ c, IsOpenImmersion (ι c) := fun c => (hι.1 c).1
  refine @HasAffineProperty.of_iSup_eq_top _ _
    AlgebraicGeometry.instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat _ _
    (ι b) _ (fun c => (⟨(ι c).opensRange, isAffineOpen_opensRange _⟩ : X.affineOpens)) ?_ ?_
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨c, q, hq⟩ := hι.2.1 x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, q, hq⟩
  · intro c
    refine isCompact_iff_compactSpace.mp ?_
    have hs : ((ι b ⁻¹ᵁ (ι c).opensRange : (Spec (CommRingCat.of (Y.w667821 b))).Opens) :
        Set (Spec (CommRingCat.of (Y.w667821 b)))) =
        (PrimeSpectrum.basicOpen (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.w667821 b) :
          Set (PrimeSpectrum (Y.w667821 b))) :=
      Set.ext fun q => hι.2.2 b c q
    have hc := PrimeSpectrum.isCompact_basicOpen
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.w667821 b)
    rw [← hs] at hc
    exact hc

def w741714 (Y : v827334 k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) : Y.w667821 c :=
  ⟨aeval Y.x p / Y.x c ^ d, w977267 Y c hp⟩

def w950040 (Y : v827334 k K) (c : Fin (Y.M + 1)) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d) :
    (Spec (CommRingCat.of (Y.w667821 c))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop ((Ideal.span (Set.range fun l => w741714 Y c (hg l))).map
    (Scheme.ΓSpecIso (CommRingCat.of (Y.w667821 c))).inv.hom)

section w874488

variable {Y : v827334 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
  {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X}
  [∀ b, IsOpenImmersion (ι b)]

theorem w274114 (hι : w634510 Y f η ι) (c : Fin (Y.M + 1)) :
    η.base (w797221 K) ∈ (ι c) ''ᵁ ⊤ := by
  rw [← (hι.1 c).2.2]
  exact ⟨_, trivial, rfl⟩

theorem w296342 (hι : w634510 Y f η ι) (hη : w029298 η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (b c : Fin (Y.M + 1)) (l : Fin s) (H : IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤))) :
    (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.w667821 c))).inv (w741714 Y c (hg l)))) ∈
      (w950040 Y b hg).ideal ⟨_, H⟩ := by
  set t : Y.w667821 b := ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ with ht
  have w571209 : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ (Spec (CommRingCat.of (Y.w667821 b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.w667821 b))).inv t) := by
    intro q hq
    rw [basicOpen_eq_of_affine]
    obtain ⟨q', -, hq'⟩ := hq
    exact (hι.2.2 b c q).mp ⟨q', hq'⟩
  have hu : IsUnit ((Spec (CommRingCat.of (Y.w667821 b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.w667821 b))).inv t)) := by
    have h0 := RingedSpace.isUnit_res_basicOpen (Spec (CommRingCat.of (Y.w667821 b))).toRingedSpace
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.w667821 b))).inv t)
    have h1 := h0.map ((Spec (CommRingCat.of (Y.w667821 b))).presheaf.map (homOfLE w571209).op).hom
    convert h1 using 1
    exact (ConcreteCategory.congr_hom ((Spec (CommRingCat.of (Y.w667821 b))).presheaf.map_comp _ _)
      _)
  obtain ⟨u, hu⟩ := hu
  have w190203 : (Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom)).base (w797221 K) ∈
      (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) := by
    have e : (ι b).base ((Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom)).base (w797221 K)) =
        η.base (w797221 K) := by
      rw [← (hι.1 b).2.2]
      rfl
    change (ι b).base _ ∈ (ι c) ''ᵁ ⊤
    rw [e]
    exact w274114 hι c
  have w094685 : (ι c).base ((Spec.map (CommRingCat.ofHom (Y.w667821 c).val.toRingHom)).base (w797221 K)) ∈
      (ι c) ''ᵁ ⊤ := ⟨_, trivial, rfl⟩
  have w594387 : ∀ a : Y.w667821 b, w430987 _ (w799134 (Y.w667821 b)) _
      ((Spec (CommRingCat.of (Y.w667821 b))).presheaf.germ _ _ w190203
        ((Spec (CommRingCat.of (Y.w667821 b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.w667821 b))).inv a))) = (a : K) := fun a => by
    rw [TopCat.Presheaf.germ_res_apply]
    exact w734520 _ _ a
  have w654060 : w430987 _ (w799134 (Y.w667821 b)) _
      ((Spec (CommRingCat.of (Y.w667821 b))).presheaf.germ _ _ w190203 u.inv) =
      (Y.x c / Y.x b)⁻¹ := by
    have h1 := congrArg (fun z => w430987 _ (w799134 (Y.w667821 b)) _
      ((Spec (CommRingCat.of (Y.w667821 b))).presheaf.germ _ _ w190203 z)) u.val_inv
    simp only [map_mul, map_one, hu, w594387 t] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have w356495 : w430987 _ (w799134 (Y.w667821 b)) _
      ((Spec (CommRingCat.of (Y.w667821 b))).presheaf.germ _ _ w190203
        ((ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.w667821 c))).inv (w741714 Y c (hg l)))))) =
      aeval Y.x (g l) / Y.x c ^ d := by
    refine (w395600 (ι b) hη (w799134 (Y.w667821 b)) (hι.1 b).2.2 _ _ _ w190203).trans ?_
    refine (w297943 η hη _ _ w190203 w094685).trans ?_
    refine (w395600 (ι c) hη (w799134 (Y.w667821 c)) (hι.1 c).2.2 _ _ _
      w094685).symm.trans ?_
    rw [Scheme.Hom.appIso_inv_app_apply]
    erw [TopCat.Presheaf.germ_res_apply]
    exact w734520 _ _ _
  have key : (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.w667821 c))).inv (w741714 Y c (hg l)))) =
      (Spec (CommRingCat.of (Y.w667821 b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of (Y.w667821 b))).inv (w741714 Y b (hg l))) *
        u.inv ^ d := by
    apply (w204863 _ (w799134 (Y.w667821 b)) _).comp
      (germ_injective_of_isIntegral _ _ w190203)
    simp only [Function.comp_apply, map_mul, map_pow]
    rw [w356495, w594387, w654060]
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    simp only [w741714, inv_div, div_pow]
    field_simp
  rw [key, w950040, Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)))

theorem w389627 (hι : w634510 Y f η ι) (b c : Fin (Y.M + 1)) :
    IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤)) := by
  have e : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) = (Spec (CommRingCat.of (Y.w667821 b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.w667821 b))).inv
        ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩) := by
    rw [basicOpen_eq_of_affine]
    ext q
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨q', -, hq'⟩ := h
      exact (hι.2.2 b c q).mp ⟨q', hq'⟩
    · obtain ⟨q', hq'⟩ := (hι.2.2 b c q).mpr h
      exact ⟨q', trivial, hq'⟩
  rw [e]
  exact (isAffineOpen_top _).basicOpen _

variable (ι) in
def w861338 {s d : ℕ} {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) : X.IdealSheafData :=
  ⨅ b, (w950040 Y b hg).map (ι b)

theorem w237569 (hι : w634510 Y f η ι) (hη : w029298 η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) : (w861338 ι hg).comap (ι c) = w950040 Y c hg := by
  apply le_antisymm
  · exact (Scheme.IdealSheafData.comap_mono (ι c) (iInf_le _ c)).trans
      (Scheme.IdealSheafData.comap_map_le _ _)
  · apply Scheme.IdealSheafData.le_of_isAffine
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, w950040,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap,
      Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [w861338, Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.mem_iInf]
    intro b
    have := w872289 hι b
    rw [Scheme.IdealSheafData.ideal_map _ _ _ (w389627 hι b c), Ideal.mem_comap]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
    exact w296342 hι hη hg b c l _

theorem w216116 (hι : w634510 Y f η ι) (hη : w029298 η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) (q : Spec (CommRingCat.of (Y.w667821 c))) :
    ∃ e : Fin s → X.presheaf.stalk ((ι c).base q),
      (∀ l, w430987 η hη _ (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
        w787969 (w861338 ι hg) ((ι c).base q) = Ideal.span (Set.range e) := by
  have hψ : Function.Bijective ((ι c).stalkMap q).hom :=
    ConcreteCategory.bijective_of_isIso ((ι c).stalkMap q)
  let w686596 : Fin s → (Spec (CommRingCat.of (Y.w667821 c))).presheaf.stalk q := fun l =>
    (Spec (CommRingCat.of (Y.w667821 c))).presheaf.germ ⊤ q trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.w667821 c))).inv (w741714 Y c (hg l)))
  have hinv : ∀ l, ((ι c).stalkMap q).hom ((inv ((ι c).stalkMap q)).hom (w686596 l)) = w686596 l :=
    fun l => by rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  refine ⟨fun l => (inv ((ι c).stalkMap q)).hom (w686596 l), fun l => ?_, ?_⟩
  · rw [← w474146 (ι c) hη (w799134 (Y.w667821 c)) (hι.1 c).2.2 q, hinv]
    exact w734520 _ _ _
  · have h1 := w653483 (ι c) (w861338 ι hg) q
    rw [w237569 hι hη hg c,
      w762146 (w950040 Y c hg) ⟨⊤, isAffineOpen_top _⟩ (x := q) trivial,
      w950040, Scheme.IdealSheafData.ofIdealTop_ideal] at h1
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
      Ideal.map_span, ← Set.range_comp] at h1
    rw [← Ideal.comap_map_of_bijective _ hψ (I := Ideal.span (Set.range _)), Ideal.map_span,
      ← Set.range_comp]
    have hcomp : (((ι c).stalkMap q).hom ∘ fun l => (inv ((ι c).stalkMap q)).hom (w686596 l)) =
        w686596 := funext hinv
    rw [hcomp]
    have h2 : Ideal.span (Set.range w686596) = Ideal.map ((ι c).stalkMap q).hom
        (w787969 (w861338 ι hg) ((ι c).base q)) := by
      rw [← h1]
      rfl
    rw [h2, Ideal.comap_map_of_bijective _ hψ]

end w874488

theorem w909423 {Y : v827334 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X}
    (hι : w634510 Y f η ι) (hη : w029298 η) {s d : ℕ} (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k)
    (hg : ∀ l, (g l).IsHomogeneous d) : ∃ J : X.IdealSheafData, ∀ (x : X) (c : Fin (Y.M + 1))
      (q : PrimeSpectrum (Y.w667821 c)), (ι c).base q = x → ∃ e : Fin s → X.presheaf.stalk x,
        (∀ l, w430987 η hη x (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
          w787969 J x = Ideal.span (Set.range e) := by
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι.1 b).1
  refine ⟨w861338 ι hg, fun x c q hx => ?_⟩
  subst hx
  exact w216116 hι hη hg c q

end w439130.w772194.v795747.w403019
