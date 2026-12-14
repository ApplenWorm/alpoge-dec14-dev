import Mathlib
import R.M48151
import R.M70167
import R.M74618
import R.M26590
import R.M13793
import R.M29553
import R.M01054

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace w947660

noncomputable def w202473 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x (Opens.mem_top x)).hom.comp (w966520 k p ⊤)

@[reducible] noncomputable def v053626 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : Algebra k (X.presheaf.stalk x) :=
  (w202473 k p x).toAlgebra

theorem w851097 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) :
    @algebraMap k (X.presheaf.stalk x) _ _ (v053626 k p x) = w202473 k p x :=
  rfl

theorem w087948 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) :
    (X.presheaf.germ U x hx).hom.comp (w966520 k p U) = w202473 k p x := by
  have hle : U ≤ (⊤ : X.Opens) := le_top
  have key : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ U x hx
      = X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x) := by
    simp
  have w415429 : (X.presheaf.germ U x hx).hom.comp (X.presheaf.map (homOfLE hle).op).hom
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom := by
    rw [← CommRingCat.hom_comp, key]
  show (X.presheaf.germ U x hx).hom.comp (w966520 k p U)
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom.comp (w966520 k p ⊤)
  rw [← w415429, RingHom.comp_assoc, w482687 k p hle]

theorem w119671 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) (a : k) :
    (X.presheaf.germ U x hx).hom (w966520 k p U a) = w202473 k p x a :=
  DFunLike.congr_fun (w087948 k p U x hx) a

theorem w930949 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U)
    [Algebra k Γ(X, U)] [Algebra k (X.presheaf.stalk x)] [Algebra Γ(X, U) (X.presheaf.stalk x)]
    (hU : algebraMap k Γ(X, U) = w966520 k p U)
    (w180757 : algebraMap k (X.presheaf.stalk x) = w202473 k p x)
    (w732136 : algebraMap Γ(X, U) (X.presheaf.stalk x) = (X.presheaf.germ U x hx).hom) :
    IsScalarTower k Γ(X, U) (X.presheaf.stalk x) := by
  refine IsScalarTower.of_algebraMap_eq' ?_
  rw [w180757, w732136, hU, w087948]

theorem w045301 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) :
    w787969 (w589244 k p I) x =
      @w516337 k _ _ _ (v053626 k p x) (w787969 I x) := by
  rcases isEmpty_or_nonempty {U : X.affineOpens // x ∈ U.1.1} with hE | ⟨⟨U, hx⟩⟩
  · have h1 : ∀ J : X.IdealSheafData, w787969 J x = ⊥ := fun J =>
      iSup_of_empty (fun U : {U : X.affineOpens // x ∈ U.1.1} =>
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (J.ideal U.1))
    rw [h1 (w589244 k p I), h1 I]
    exact (@w931911 k _ _ _ (v053626 k p x)).symm
  · have hU : IsAffineOpen U.1 := U.2
    let w779695 : Algebra k Γ(X, U.1) := w574930 k p U.1
    let w286884 : Algebra k (X.presheaf.stalk x) := v053626 k p x
    let w411358 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
      (X.presheaf.germ U.1 x hx).hom.toAlgebra
    have : IsScalarTower k Γ(X, U.1) (X.presheaf.stalk x) :=
      w930949 k p U.1 x hx rfl rfl rfl
    have : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
      w595783 k p U rfl
    have w007484 : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    rw [w259104 (w589244 k p I) x U hx,
      w259104 I x U hx, w281606]
    exact w384845 (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (I.ideal U)

theorem w914206 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ)
    (I : X.IdealSheafData) (x : X) :
    w787969 (w636749 k p r I) x =
      @w307510 k _ _ _ (v053626 k p x) r (w787969 I x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have h := w045301 k p (w636749 k p r I) x
      rw [w354027, h, ih, w280806]

theorem w555715 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n : ℕ) (h : ((n + 1 : ℕ) : ℕ∞) ≤ w900427 I x) :
    (n : ℕ∞) ≤ w900427 (w589244 k p I) x := by
  rw [w159193] at h ⊢
  rw [w045301 k p I x]
  have key := @w768549 k _ _ _ (v053626 k p x)
    (w787969 I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + 1) h
  rwa [Nat.add_sub_cancel] at key

theorem w905012 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n r : ℕ) (h : ((n + r : ℕ) : ℕ∞) ≤ w900427 I x) :
    (n : ℕ∞) ≤ w900427 (w636749 k p r I) x := by
  rw [w159193] at h ⊢
  rw [w914206 k p r I x]
  have key := @w234969 k _ _ _ (v053626 k p x)
    (w787969 I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + r) r h
  rwa [Nat.add_sub_cancel] at key

theorem w071150 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (r m : ℕ) :
    w185976 I m ⊆ w185976 (w636749 k p r I) (m - r) := by
  rcases Nat.lt_or_ge m r with h | h
  · rw [show m - r = 0 from Nat.sub_eq_zero_of_le (le_of_lt h), w846722]
    exact Set.subset_univ _
  · intro x hx
    rw [w995370] at hx ⊢
    refine w905012 k p I x (m - r) r ?_
    rw [Nat.sub_add_cancel h]
    exact hx

private theorem w815988 (k : Type u) [CommRing k] (R : Type u)
    [CommRing R] [Algebra k R] (e : k ≃+* R) (he : ∀ x : k, e x = algebraMap k R x) :
    Algebra.FormallySmooth k R := by
  have : Algebra.FormallySmooth k k := inferInstance
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := e) (fun x => he x))

theorem w175508 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) [Algebra k Γ(X, U)]
    (h : algebraMap k Γ(X, U) = w966520 k p U) :
    Algebra.FormallySmooth k Γ(X, U) := by
  have hQ : RingHom.Smooth (p.appLE ⊤ U (w270770 k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (w270770 k p U)
  let w167496 : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (w270770 k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have : Algebra.FormallySmooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hS.formallySmooth
  let w000287 : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toAlgebra
  have : Algebra.FormallySmooth k Γ(Spec (CommRingCat.of k), ⊤) :=
    w815988 k Γ(Spec (CommRingCat.of k), ⊤)
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv (fun _ => rfl)
  have : IsScalarTower k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    IsScalarTower.of_algebraMap_eq' (h.trans rfl)
  exact Algebra.FormallySmooth.comp k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U)

private theorem w422050 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) : IsNoetherianRing Γ(X, U) := by
  have : IsNoetherianRing k := inferInstance
  have hQ : RingHom.Smooth (p.appLE ⊤ U (w270770 k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (w270770 k p U)
  let w167496 : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (w270770 k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have e : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have : IsNoetherianRing Γ(Spec (CommRingCat.of k), ⊤) :=
    isNoetherianRing_of_surjective k (↥Γ(Spec (CommRingCat.of k), ⊤)) e.toRingHom e.surjective
  obtain ⟨n, f, hf, -⟩ := hS.finitePresentation
  exact isNoetherianRing_of_surjective
    (MvPolynomial (Fin n) (↥Γ(Spec (CommRingCat.of k), ⊤))) (↥Γ(X, U)) f.toRingHom hf

theorem w260265 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    IsNoetherianRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := ⟨fun U => w422050 k p U.1 U.2⟩
  infer_instance

private theorem w907608 (X : Scheme.{u}) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U :=
  ⟨(X.affineCover.f (X.affineCover.idx x)).opensRange, X.affineCover.covers x,
    isAffineOpen_opensRange _⟩

theorem w895833 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    @Algebra.FormallySmooth k _ _ _ (v053626 k p x) := by
  obtain ⟨U, hxU, hU⟩ := w907608 X x
  let w146699 : Algebra k Γ(X, U) := w574930 k p U
  let w755396 : Algebra k (X.presheaf.stalk x) := v053626 k p x
  let w489340 : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have w757284 : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    w930949 k p U x hxU rfl rfl rfl
  have w213655 : Algebra.FormallySmooth k Γ(X, U) := w175508 k p U hU rfl
  have w805468 : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have w385018 : Algebra.FormallySmooth Γ(X, U) (X.presheaf.stalk x) :=
    Algebra.FormallySmooth.of_isLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  exact Algebra.FormallySmooth.comp k Γ(X, U) (X.presheaf.stalk x)

private theorem w883339 (k A B : Type u) [CommRing k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (M : Submonoid A) [IsLocalization M B]
    (hfin : Module.Finite A (KaehlerDifferential k A)) :
    Module.Finite B (KaehlerDifferential k B) := by
  have := hfin
  have : IsLocalizedModule M (KaehlerDifferential.map k k A B) := inferInstance
  have hbc : IsBaseChange B (KaehlerDifferential.map k k A B) :=
    IsLocalizedModule.isBaseChange M B (KaehlerDifferential.map k k A B)
  have : Module.Finite B (TensorProduct A B (KaehlerDifferential k A)) := inferInstance
  exact Module.Finite.equiv hbc.equiv

theorem w427356 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := v053626 k p x
    Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let w755396 : Algebra k (X.presheaf.stalk x) := v053626 k p x
  show Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x))
  obtain ⟨U, hxU, w581553⟩ := w907608 X x
  let w167496 : Algebra k Γ(X, U) := w574930 k p U
  let w489340 : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    w930949 k p U x hxU rfl rfl rfl
  have : IsLocalization (w581553.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := w581553.isLocalization_stalk ⟨x, hxU⟩
  have : Module.FinitePresentation Γ(X, U) (KaehlerDifferential k Γ(X, U)) :=
    w595783 k p ⟨U, w581553⟩ rfl
  exact w883339 k Γ(X, U) (X.presheaf.stalk x)
    (w581553.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl inferInstance

private theorem w825253 (k : Type u) [Field k] (A : Type u)
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    [Module.Finite A (KaehlerDifferential k A)] :
    Module.Free A (KaehlerDifferential k A) := by
  have _h1 : Module.FinitePresentation A (KaehlerDifferential k A) :=
    Module.finitePresentation_of_finite ..
  have _h2 : Module.Projective A (KaehlerDifferential k A) := inferInstance
  have w252761 : Module.Flat A (KaehlerDifferential k A) := inferInstance
  exact Module.free_of_flat_of_isLocalRing

theorem w331287 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := v053626 k p x
    Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let w286884 : Algebra k (X.presheaf.stalk x) := v053626 k p x
  have w865784 : IsNoetherianRing (X.presheaf.stalk x) := w260265 k p x
  have w074724 : Algebra.FormallySmooth k (X.presheaf.stalk x) := w895833 k p x
  have w572167 : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    w427356 k p x
  exact w825253 k (X.presheaf.stalk x)

theorem w484178 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : X.presheaf.stalk x) := by
  have w713276 : ((n : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk : IsUnit ((n : ℕ) : k) := IsUnit.mk0 _ w713276
  have h := hk.map (w202473 k p x)
  rwa [map_natCast] at h

private theorem w217300 (k : Type u) [Field k] [CharZero k] (L : Type u)
    [Field L] [Algebra k L] (A₀ : Type u) [CommRing A₀] [IsDomain A₀] [Algebra k A₀] [Algebra A₀ L]
    [IsScalarTower k A₀ L] [Algebra.FormallySmooth k A₀] [Algebra.IsAlgebraic A₀ L]
    (hinj : Function.Injective (algebraMap A₀ L)) :
    Algebra.FormallySmooth k L := by
  have hunit : ∀ y : nonZeroDivisors A₀, IsUnit (algebraMap A₀ L y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr (fun hy => ?_)
    have h0 : (y : A₀) = 0 := hinj (by rw [hy, map_zero])
    exact nonZeroDivisors.coe_ne_zero y h0
  let w134657 : Algebra (FractionRing A₀) L := (IsLocalization.lift hunit).toAlgebra
  have w394685 : IsScalarTower k A₀ (FractionRing A₀) := inferInstance
  have w861174 : IsScalarTower A₀ (FractionRing A₀) L :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq hunit a).symm)
  have w464315 : IsScalarTower k (FractionRing A₀) L := by
    refine IsScalarTower.of_algebraMap_eq (fun c => ?_)
    rw [IsScalarTower.algebraMap_apply k A₀ (FractionRing A₀) c,
      ← IsScalarTower.algebraMap_apply A₀ (FractionRing A₀) L,
      ← IsScalarTower.algebraMap_apply k A₀ L]
  have w174891 : Algebra.FormallySmooth A₀ (FractionRing A₀) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A₀)
  have w538178 : Algebra.FormallySmooth k (FractionRing A₀) :=
    Algebra.FormallySmooth.comp k A₀ (FractionRing A₀)
  have w255091 : CharZero (FractionRing A₀) :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap k (FractionRing A₀)))
  have w902243 : Algebra.IsAlgebraic (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    obtain ⟨q, w190203, hqa⟩ := (Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic A₀ a)
    refine ⟨q.map (algebraMap A₀ (FractionRing A₀)), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff
        (IsFractionRing.injective A₀ (FractionRing A₀))).mpr w190203
    · rw [Polynomial.aeval_map_algebraMap]
      exact hqa
  have w623111 : Algebra.IsSeparable (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    exact (minpoly.irreducible
      ((Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic (FractionRing A₀) a).isIntegral)).separable
  have w534607 : Algebra.FormallyEtale (FractionRing A₀) L :=
    Algebra.FormallyEtale.of_isSeparable ..
  have w222746 : Algebra.FormallySmooth (FractionRing A₀) L := inferInstance
  exact Algebra.FormallySmooth.comp k (FractionRing A₀) L

private theorem w816480 (k : Type u) [Field k] [CharZero k]
    (L : Type u) [Field L] [Algebra k L] {ι : Type u} {x : ι → L}
    (hx : IsTranscendenceBasis k x) : Algebra.FormallySmooth k L := by
  have hai : AlgebraicIndependent k x := hx.1
  have w409828 : Algebra.FormallySmooth k ↥(Algebra.adjoin k (Set.range x)) :=
    Algebra.FormallySmooth.of_equiv hai.aevalEquiv
  have w646038 : Algebra.IsAlgebraic ↥(Algebra.adjoin k (Set.range x)) L := hx.isAlgebraic
  have w365949 : IsDomain ↥(Algebra.adjoin k (Set.range x)) := inferInstance
  exact w217300 k L ↥(Algebra.adjoin k (Set.range x))
    (fun a b h => Subtype.ext h)

private theorem w262160 (k : Type u) [Field k] [CharZero k] (L : Type u) [Field L]
    [Algebra k L] : Algebra.FormallySmooth k L := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis k L
  exact w816480 k L hB

theorem w996307 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X)
    [Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x))]
    (_h : algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x)) =
      (IsLocalRing.residue (X.presheaf.stalk x)).comp (w202473 k p x)) :
    Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
  w262160 k (IsLocalRing.ResidueField (X.presheaf.stalk x))

theorem w746281 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (x : X) {r : ℕ} (hr : w900427 I x = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    w900427 (w636749 k p j I) x = ((r - j : ℕ) : ℕ∞) := by
  let w286884 : Algebra k (X.presheaf.stalk x) := v053626 k p x
  have w865784 : IsNoetherianRing (X.presheaf.stalk x) := w260265 k p x
  have w074724 : Algebra.FormallySmooth k (X.presheaf.stalk x) := w895833 k p x
  have w572167 : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    w427356 k p x
  have w449717 : Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    w331287 k p x
  let w912319 : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    ((IsLocalRing.residue (X.presheaf.stalk x)).comp (w202473 k p x)).toAlgebra
  have w757284 : IsScalarTower k (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have w302799 : Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    w996307 k p x rfl
  obtain ⟨h, y, δ, w477261, hδ⟩ := w477743 k (X.presheaf.stalk x)
  have hI' : w770989 (w787969 I x) = (r : ℕ∞) := by
    rw [← w119595]; exact hr
  rw [w119595, w914206 k p j I x]
  exact w643612 k y δ hδ w477261
    (fun n hn => w484178 k p x hn) hI' hj

private theorem w168211 (a : ℕ∞) : a = ⊤ ∨ ∃ n : ℕ, a = (n : ℕ∞) := by
  rcases eq_or_ne a ⊤ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨a.toNat, (ENat.natCast_toNat h).symm⟩

theorem w556442 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    {r m : ℕ} (h : r < m) :
    w185976 (w636749 k p r I) (m - r) = w185976 I m := by
  refine Set.Subset.antisymm ?_ (w071150 k p I r m)
  intro x hx
  rw [w995370] at hx ⊢
  rcases w168211 (w900427 I x) with htop | ⟨n, hn⟩
  · rw [htop]
    exact le_top
  · rcases Nat.lt_or_ge n r with hnr | hrn
    · exfalso
      have w579418 : w900427 (w636749 k p n I) x = ((n - n : ℕ) : ℕ∞) :=
        w746281 k p I x hn le_rfl
      simp only [Nat.sub_self, Nat.cast_zero] at w579418
      have hsplit : r - n + n = r := by omega
      have w081924 : w636749 k p (r - n + n) I =
          w636749 k p (r - n) (w636749 k p n I) :=
        w608457 k p (r - n) n I
      rw [hsplit] at w081924
      have hle : w636749 k p n I ≤ w636749 k p r I := by
        rw [w081924]
        exact w459735 k p (r - n) (w636749 k p n I)
      have h1 : w900427 (w636749 k p r I) x ≤ 0 := by
        have h2 := w599721 hle x
        rwa [w579418] at h2
      have h3 : ((m - r : ℕ) : ℕ∞) ≤ 0 := le_trans hx h1
      have h4 : m - r ≤ 0 := by exact_mod_cast h3
      omega
    · have key : w900427 (w636749 k p r I) x = ((n - r : ℕ) : ℕ∞) :=
        w746281 k p I x hn hrn
      rw [key] at hx
      have hmn : m - r ≤ n - r := by exact_mod_cast hx
      have hmn' : m ≤ n := by omega
      rw [hn]
      exact_mod_cast hmn'

theorem w094262 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) :
    ((w636749 k p (m - 1) I).support : Set X) = w185976 I m := by
  have h1 : m - 1 < m := by omega
  have h2 : m - (m - 1) = 1 := by omega
  have h3 := w556442 k p I (r := m - 1) (m := m) h1
  rw [h2] at h3
  rw [← h3]
  ext x
  exact (w344998 (w636749 k p (m - 1) I) x).symm

theorem w016028 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) : IsClosed (w185976 I m) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [w846722]
    exact isClosed_univ
  · have hm1 : 1 ≤ m := by omega
    rw [← w094262           k p I hm1]
    exact (w636749          k p (m - 1) I).support.2

private theorem w659955 {X : Scheme.{u}} (J : X.IdealSheafData)
    (w513829 : (J.support : Set X) = (∅ : Set X)) (U : X.affineOpens) :
    J.ideal U = ⊤ := by
  have hcover : (⨆ f : (J.ideal U : Set Γ(X, U.1)), X.basicOpen (f : Γ(X, U.1))) = U.1 := by
    refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, U.1))) ?_
    rw [SetLike.le_def]
    intro x hxU
    have hxs : x ∉ J.support := by
      intro hc
      have hmem : x ∈ (J.support : Set X) := hc
      rw [w513829] at hmem
      simp at hmem
    have hnle : ¬ w787969 J x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := fun hc =>
      hxs ((w049242 J x).mpr hc)
    rw [w259104 J x U hxU, Ideal.map_le_iff_le_comap,
      SetLike.not_le_iff_exists] at hnle
    obtain ⟨a, ha, w158765⟩ := hnle
    have hbo : x ∈ X.basicOpen a := by
      refine (X.mem_basicOpen a x hxU).mpr ?_
      by_contra hc
      exact w158765 (Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr
        (mem_nonunits_iff.mpr hc)))
    exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hbo⟩
  have w477261 := (IsAffineOpen.iSup_basicOpen_eq_self_iff U.2).mp hcover
  rwa [Ideal.span_eq] at w477261

theorem w430868 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) (h : w185976 I (m + 1) = (∅ : Set X)) :
    w636749 k p m I = ⊤ := by
  have hsupp : ((w636749 k p m I).support : Set X) = (∅ : Set X) := by
    have h2 := w094262 k p I (m := m + 1) (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at h2
    exact h2.trans h
  refine le_antisymm le_top ?_
  intro U
  rw [w659955 (w636749 k p m I) hsupp U]
  exact le_top

end w947660
