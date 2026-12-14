import Mathlib
import R.M25534
import R.M73645
import R.M66343
import R.M97060
import R.M90391
import R.M26590
import R.M62299
import R.M91027
import R.M30102
import R.M01475
import R.M19847
import R.M99152
import R.M27649

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace w947660

theorem w715600 {V P : Scheme.{u}}
    (h : topologicalKrullDim ↥V = topologicalKrullDim ↥P) :
    w217395 V = w217395 P := by
  rw [w778006, w778006, h]

theorem w012439 (X : Scheme.{u}) (U : X.Opens) (x : U.toScheme) :
    ringKrullDim (U.toScheme.presheaf.stalk x) = ringKrullDim (X.presheaf.stalk (U.ι.base x)) := by
  have : IsIso (Scheme.Hom.stalkMap U.ι x) := inferInstance
  exact (ringKrullDim_eq_of_ringEquiv
    (asIso (Scheme.Hom.stalkMap U.ι x)).commRingCatIsoToRingEquiv).symm

private theorem w527183 {X : Scheme.{u}} (U : X.Opens)
    (y : U.toScheme) (h : IsNoetherianRing (X.presheaf.stalk (U.ι.base y))) :
    IsNoetherianRing (U.toScheme.presheaf.stalk y) := by
  have : IsIso (Scheme.Hom.stalkMap U.ι y) := inferInstance
  have := h
  exact isNoetherianRing_of_ringEquiv _
    (asIso (Scheme.Hom.stalkMap U.ι y)).commRingCatIsoToRingEquiv

theorem w974877 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian X]
    {U : X.Opens} {m : ℕ} (c : w624375 p U m) (x : X) (hx : x ∈ U) :
    ringKrullDim (X.presheaf.stalk x) ≤ ((m : ℕ∞) : WithBot ℕ∞) := by
  have := c.w790410
  have : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) :=
    w527183 U _ inferInstance
  have h1 : ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme))
      ≤ ((m : ℕ∞) : WithBot ℕ∞) :=
    w517998 c.map (⟨x, hx⟩ : U.toScheme)
  rw [w012439 X U (⟨x, hx⟩ : U.toScheme)] at h1
  exact h1

theorem w522076 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian X]
    {U : X.Opens} {m : ℕ} (c : w624375 p U m) (hU : IsAffineOpen U)
    (w713276 : (U : Set ↥X).Nonempty) :
    ((m : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X := by
  obtain ⟨x, hx, w005232⟩ := w600467 U hU w713276
  have : IsAffine U.toScheme := hU
  have := c.w790410
  have : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) :=
    w527183 U _ inferInstance
  have h1 : ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme))
      = ((m : ℕ∞) : WithBot ℕ∞) :=
    w513317 c.map (⟨x, hx⟩ : U.toScheme) w005232
  have h2 := w012439 X U (⟨x, hx⟩ : U.toScheme)
  have h3 := w423255 X (U.ι.base (⟨x, hx⟩ : U.toScheme))
  calc ((m : ℕ∞) : WithBot ℕ∞)
      = ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) := h1.symm
    _ = ringKrullDim (X.presheaf.stalk (U.ι.base (⟨x, hx⟩ : U.toScheme))) := h2
    _ ≤ topologicalKrullDim ↥X := h3

private theorem w896590 (K : Type v) (D : Type w) [Field K]
    [CommRing D] [IsDomain D] [Algebra K D] [Algebra.EssFiniteType K D]
    [Algebra.FormallyUnramified K D] : IsField D := by
  have : Algebra.FormallyUnramified D (FractionRing D) :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors D)
  have : Algebra.EssFiniteType D (FractionRing D) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing D) (nonZeroDivisors D)
  have : Algebra.FormallyUnramified K (FractionRing D) :=
    Algebra.FormallyUnramified.comp K D (FractionRing D)
  have : Algebra.EssFiniteType K (FractionRing D) :=
    Algebra.EssFiniteType.comp K D (FractionRing D)
  have : Algebra.IsSeparable K (FractionRing D) :=
    (Algebra.FormallyUnramified.iff_isSeparable K (FractionRing D)).mp inferInstance
  have : Algebra.IsIntegral K D :=
    ⟨fun y => (Algebra.IsSeparable.isIntegral K (algebraMap D (FractionRing D) y)).tower_bot
      (IsFractionRing.injective D (FractionRing D))⟩
  exact isField_of_isIntegral_of_isField' (Field.toIsField K)

private theorem w353134 (R : Type v) (D : Type w) [CommRing R]
    [CommRing D] [IsDomain D] [Algebra R D] [Algebra.EssFiniteType R D]
    [Algebra.FormallyUnramified R D]
    (p : Ideal R) (hp : p.IsPrime) (w441061 : ∀ r : R, algebraMap R D r = 0 ↔ r ∈ p)
    (Q : Ideal D) (hQ : Q.IsPrime) (w894379 : ∀ r : R, algebraMap R D r ∈ Q → r ∈ p) :
    Q = ⊥ := by
  have := hp
  have := hQ
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  obtain ⟨M, w357003⟩ : ∃ M : Submonoid D, M = Submonoid.map (algebraMap R D) p.primeCompl :=
    ⟨_, rfl⟩
  have w812930 : ∀ r : R, r ∈ p.primeCompl → algebraMap R D r ∈ M := by
    intro r hr
    rw [w357003]
    exact Submonoid.mem_map.mpr ⟨r, hr, rfl⟩
  have w625586 : M ≤ nonZeroDivisors D := by
    intro z hz
    rw [w357003] at hz
    obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.mp hz
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    exact hr ((w441061 r).mp h0)
  have : IsDomain (Localization M) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization M) w625586
  have : Algebra.FormallyUnramified D (Localization M) :=
    Algebra.FormallyUnramified.of_isLocalization M
  have : Algebra.EssFiniteType D (Localization M) :=
    Algebra.EssFiniteType.of_isLocalization (Localization M) M
  have : Algebra.FormallyUnramified R (Localization M) :=
    Algebra.FormallyUnramified.comp R D (Localization M)
  have : Algebra.EssFiniteType R (Localization M) :=
    Algebra.EssFiniteType.comp R D (Localization M)
  have w579418 : ∀ a : R, a ∈ p → algebraMap R (Localization M) a = 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply R D (Localization M) a, (w441061 a).mpr ha, map_zero]
  have w459090 : ∀ z : nonZeroDivisors (R ⧸ p),
      IsUnit (Ideal.Quotient.lift p (algebraMap R (Localization M)) w579418 (z : R ⧸ p)) := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have w713276 : (Ideal.Quotient.mk p r) ≠ 0 := nonZeroDivisors.ne_zero hz
    have hrp : r ∈ p.primeCompl := fun hmem => w713276 (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    have h1 : Ideal.Quotient.lift p (algebraMap R (Localization M)) w579418
        (Ideal.Quotient.mk p r) = algebraMap D (Localization M) (algebraMap R D r) := by
      rw [Ideal.Quotient.lift_mk, IsScalarTower.algebraMap_apply R D (Localization M) r]
    rw [h1]
    exact IsLocalization.map_units (Localization M) ⟨algebraMap R D r, w812930 r hrp⟩
  let _ : Algebra (FractionRing (R ⧸ p)) (Localization M) :=
    RingHom.toAlgebra (IsLocalization.lift w459090 : FractionRing (R ⧸ p) →+* Localization M)
  have : IsScalarTower R (FractionRing (R ⧸ p)) (Localization M) := by
    refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
    have h3 : algebraMap R (FractionRing (R ⧸ p)) r
        = algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p r) :=
      IsScalarTower.algebraMap_apply R (R ⧸ p) (FractionRing (R ⧸ p)) r
    rw [h3, RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq, Ideal.Quotient.lift_mk]
  have : Algebra.EssFiniteType (FractionRing (R ⧸ p)) (Localization M) :=
    Algebra.EssFiniteType.of_comp R (FractionRing (R ⧸ p)) (Localization M)
  have : Algebra.FormallyUnramified (FractionRing (R ⧸ p)) (Localization M) := by
    apply Algebra.FormallyUnramified.of_restrictScalars (R := R)
  have w291879 : IsField (Localization M) :=
    w896590 (FractionRing (R ⧸ p)) (Localization M)
  by_contra w759951
  obtain ⟨y, w879846, hy0⟩ : ∃ y ∈ Q, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact w759951 ((Submodule.eq_bot_iff Q).mpr hcon)
  have hdisj : Disjoint (M : Set D) ((Q : Set D)) := by
    rw [Set.disjoint_left]
    intro z w926280 w500641
    rw [w357003] at w926280
    obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.mp w926280
    exact hr (w894379 r w500641)
  have hQP : (Q.map (algebraMap D (Localization M))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M (Localization M) Q hQ hdisj
  have hyL : algebraMap D (Localization M) y ≠ 0 := by
    intro h0
    refine hy0 (IsLocalization.injective (Localization M) w625586 ?_)
    rw [h0, map_zero]
  obtain ⟨z, hz⟩ := w291879.mul_inv_cancel hyL
  have hmem : algebraMap D (Localization M) y ∈ Q.map (algebraMap D (Localization M)) :=
    Ideal.mem_map_of_mem _ w879846
  have w313712 : (1 : Localization M) ∈ Q.map (algebraMap D (Localization M)) := by
    rw [← hz]
    exact Ideal.mul_mem_right z _ hmem
  exact hQP.ne_top ((Ideal.eq_top_iff_one _).mpr w313712)

private theorem w136661 (R : Type v) (S : Type w) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (q q' : Ideal S) (hq : q.IsPrime) (hq' : q'.IsPrime) (hle : q ≤ q')
    (hc : q.comap (algebraMap R S) = q'.comap (algebraMap R S)) : q = q' := by
  have := hq
  have := hq'
  have : IsDomain (S ⧸ q) := Ideal.Quotient.isDomain q
  have : Algebra.FormallyUnramified R (S ⧸ q) :=
    Algebra.FormallyUnramified.of_surjective (Ideal.Quotient.mkₐ R q) Ideal.Quotient.mk_surjective
  have : Algebra.EssFiniteType S (S ⧸ q) :=
    Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ S q) Ideal.Quotient.mk_surjective
  have : Algebra.EssFiniteType R (S ⧸ q) := Algebra.EssFiniteType.comp R S (S ⧸ q)
  have w062960 : ∀ r : R, algebraMap R (S ⧸ q) r = Ideal.Quotient.mk q (algebraMap R S r) :=
    fun r => IsScalarTower.algebraMap_apply R S (S ⧸ q) r
  have hQ : (q'.map (Ideal.Quotient.mk q)).IsPrime := by
    refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker]
    exact hle
  have hbot : q'.map (Ideal.Quotient.mk q) = ⊥ := by
    refine w353134 R (S ⧸ q) (q.comap (algebraMap R S))
      inferInstance ?_ (q'.map (Ideal.Quotient.mk q)) hQ ?_
    · intro r
      rw [w062960 r, Ideal.Quotient.eq_zero_iff_mem]
      exact Iff.rfl
    · intro r hr
      rw [w062960 r] at hr
      have hmem : algebraMap R S r ∈ q' := (Ideal.mem_quotient_iff_mem hle).mp hr
      rw [hc]
      exact hmem
  refine le_antisymm hle ?_
  intro z hz
  have w808970 : Ideal.Quotient.mk q z ∈ q'.map (Ideal.Quotient.mk q) := Ideal.mem_map_of_mem _ hz
  rw [hbot] at w808970
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp w808970)

private theorem w916831 (R : Type v) (S : Type w) [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro a b hab
  have hle : a.asIdeal ≤ b.asIdeal := hab.le
  refine lt_of_le_of_ne ?_ ?_
  · exact Ideal.comap_mono hle
  · intro heq
    refine absurd ?_ (ne_of_lt hab)
    exact PrimeSpectrum.ext (w136661 R S a.asIdeal b.asIdeal a.isPrime b.isPrime hle
      (congrArg PrimeSpectrum.asIdeal heq))

theorem w282634 (R : Type v) (S : Type w)
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
    [Algebra.FormallyUnramified R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  exact Order.krullDim_le_of_strictMono _ (w916831 R S)

private theorem w742351 {A B R S : Type u} [CommRing A]
    [CommRing B] [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] (φ : A →+* B) (w129223 : A →+* R) (w889255 : B →+* S) (ψ : R →+* S)
    (w961900 : Submonoid A) (w701186 : Submonoid B) (hφ : RingHom.Etale φ)
    (w463669 : @IsLocalization A _ w961900 R _ w129223.toAlgebra)
    (w169534 : @IsLocalization B _ w701186 S _ w889255.toAlgebra)
    (hcomm : ∀ a : A, ψ (w129223 a) = w889255 (φ a)) (hlocal : IsLocalHom ψ) :
    ringKrullDim S ≤ ringKrullDim R := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra A R := w129223.toAlgebra
  let _ : Algebra B S := w889255.toAlgebra
  let _ : Algebra R S := ψ.toAlgebra
  let _ : Algebra A S := (w889255.comp φ).toAlgebra
  have : IsLocalization w961900 R := w463669
  have : IsLocalization w701186 S := w169534
  have : Algebra.Etale A B := hφ
  have : IsLocalHom (algebraMap R S) := hlocal
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun a => (hcomm a).symm
  have : Algebra.FormallyUnramified A B := inferInstance
  have : Algebra.FiniteType A B := inferInstance
  have : Algebra.EssFiniteType A B := inferInstance
  have : Algebra.FormallyUnramified B S := Algebra.FormallyUnramified.of_isLocalization (M := w701186)
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S w701186
  have : Algebra.FormallyUnramified A S := Algebra.FormallyUnramified.comp A B S
  have : Algebra.EssFiniteType A S := Algebra.EssFiniteType.comp A B S
  have : Algebra.FormallyUnramified R S := Algebra.FormallyUnramified.localization_base w961900
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.of_comp A R S
  exact w282634 R S

theorem w499090 {Y W : Scheme.{u}} (f : Y ⟶ W)
    [AlgebraicGeometry.Etale f] (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)]
    [IsNoetherianRing (W.presheaf.stalk (f.base y))] :
    ringKrullDim (Y.presheaf.stalk y) ≤ ringKrullDim (W.presheaf.stalk (f.base y)) := by
  have hf : AlgebraicGeometry.Etale f := inferInstance
  obtain ⟨U, hxU, hU⟩ := Scheme.w907608 (X := W) (f.base y)
  obtain ⟨V₀, w576740, w846249⟩ := Scheme.w907608 (X := Y) y
  have w441031 : y ∈ (V₀ ⊓ f ⁻¹ᵁ U : Y.Opens) := ⟨w576740, hxU⟩
  obtain ⟨g, w053551, hyg⟩ :=
    w846249.exists_basicOpen_le (⟨y, w441031⟩ : (V₀ ⊓ f ⁻¹ᵁ U : Y.Opens)) w576740
  have hV : IsAffineOpen (Y.basicOpen g) := w846249.basicOpen g
  have hVU : Y.basicOpen g ≤ f ⁻¹ᵁ U := le_trans w053551 inf_le_right
  have hyV : y ∈ Y.basicOpen g := hyg
  have w732136 : f.appLE U (Y.basicOpen g) hVU ≫ Y.presheaf.germ (Y.basicOpen g) y hyV
      = W.presheaf.germ U (f.base y) hxU ≫ f.stalkMap y := by
    simp [Scheme.Hom.appLE]
  have w468319 : RingHom.Etale (f.appLE U (Y.basicOpen g) hVU).hom :=
    AlgebraicGeometry.HasRingHomProperty.appLE (P := @AlgebraicGeometry.Etale) f hf
      ⟨U, hU⟩ ⟨Y.basicOpen g, hV⟩ hVU
  refine w742351 (f.appLE U (Y.basicOpen g) hVU).hom
    (W.presheaf.germ U (f.base y) hxU).hom
    (Y.presheaf.germ (Y.basicOpen g) y hyV).hom (f.stalkMap y).hom
    (hU.primeIdealOf ⟨f.base y, hxU⟩).asIdeal.primeCompl
    (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl w468319
    (hU.isLocalization_stalk ⟨f.base y, hxU⟩)
    (hV.isLocalization_stalk ⟨y, hyV⟩) (fun a => ?_) inferInstance
  exact congrArg (fun t : Γ(W, U) ⟶ Y.presheaf.stalk y => t.hom a) w732136.symm

theorem w945862 {V P : Scheme.{u}} (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] [AlgebraicGeometry.IsLocallyNoetherian P] :
    topologicalKrullDim ↥V ≤ topologicalKrullDim ↥P := by
  have : AlgebraicGeometry.IsLocallyNoetherian V :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  refine w581986 V
    (topologicalKrullDim ↥P) ?_
  intro y
  have : IsNoetherianRing (V.presheaf.stalk y) := inferInstance
  have : IsNoetherianRing (P.presheaf.stalk (f.base y)) := inferInstance
  exact le_trans (w499090 f y)
    (w423255 P (f.base y))

theorem w535270 {V P : Scheme.{u}} (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] [AlgebraicGeometry.IsLocallyNoetherian P]
    (hP : topologicalKrullDim ↥P < ⊤) :
    w217395 V ≤ w217395 P :=
  w031726 _ _ (w945862 f) hP

private theorem w739343 {k : Type u} [Field k]
    {P : Scheme.{u}} (w462872 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth w462872] :
    AlgebraicGeometry.IsLocallyNoetherian P := by
  refine ⟨fun U => ?_⟩
  exact @w411460 k _ _ P w462872 _ U (w574930 k w462872 U.1)
    (w689981 k w462872 U.1)

theorem w246986 {k : Type u} [Field k] {V P : Scheme.{u}}
    (w462872 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth w462872] (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] :
    topologicalKrullDim ↥V ≤ topologicalKrullDim ↥P := by
  have : AlgebraicGeometry.IsLocallyNoetherian P :=
    w739343 w462872
  exact w945862 f

theorem w815732 {k : Type u} [Field k] {V P : Scheme.{u}}
    (w462872 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth w462872] (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] (hP : topologicalKrullDim ↥P < ⊤) :
    w217395 V ≤ w217395 P :=
  w031726 _ _
    (w246986 w462872 f) hP

private theorem w264619 (R S : Type u) [CommRing R] [CommRing S]
    (h : ∀ l : LTSeries (PrimeSpectrum R), ∃ l' : LTSeries (PrimeSpectrum S),
      l.length = l'.length) :
    ringKrullDim R ≤ ringKrullDim S := by
  show (⨆ l : LTSeries (PrimeSpectrum R), (l.length : WithBot ℕ∞)) ≤ ringKrullDim S
  refine iSup_le fun l => ?_
  obtain ⟨l', hl'⟩ := h l
  rw [hl']
  exact Order.LTSeries.length_le_krullDim l'

private theorem w218945 (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (p : PrimeSpectrum R) (Q : PrimeSpectrum S)
    (h : p ≤ PrimeSpectrum.comap (algebraMap R S) Q) :
    ∃ P : PrimeSpectrum S, P ≤ Q ∧ PrimeSpectrum.comap (algebraMap R S) P = p := by
  rcases eq_or_lt_of_le h with heq | hlt
  · exact ⟨Q, le_rfl, heq.symm⟩
  · obtain ⟨hgd⟩ := (inferInstance : Algebra.HasGoingDown R S)
    have hle : p.asIdeal ≤ Ideal.comap (algebraMap R S) Q.asIdeal := by
      have h1 := (PrimeSpectrum.asIdeal_le_asIdeal p
        (PrimeSpectrum.comap (algebraMap R S) Q)).mpr (le_of_lt hlt)
      rwa [PrimeSpectrum.comap_asIdeal] at h1
    have w713276 : p.asIdeal ≠ Ideal.comap (algebraMap R S) Q.asIdeal := by
      intro w214820
      have w421363 : p = PrimeSpectrum.comap (algebraMap R S) Q := by
        apply PrimeSpectrum.ext
        rw [PrimeSpectrum.comap_asIdeal]
        exact w214820
      exact (ne_of_lt hlt) w421363
    have hlt' : p.asIdeal < Ideal.under R Q.asIdeal := lt_of_le_of_ne hle w713276
    obtain ⟨P, hPQ, hPp, w430147⟩ := hgd Q.asIdeal hlt'
    refine ⟨⟨P, hPp⟩, (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hPQ, ?_⟩
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal]
    exact w430147.over.symm

private theorem w755009 (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] :
    ∀ (n : ℕ) (l : LTSeries (PrimeSpectrum R)), l.length = n → ∀ Q : PrimeSpectrum S,
      l.last ≤ PrimeSpectrum.comap (algebraMap R S) Q →
      ∃ l' : LTSeries (PrimeSpectrum S), l'.length = n ∧ l'.last ≤ Q ∧
        PrimeSpectrum.comap (algebraMap R S) l'.last = l.last := by
  intro n
  induction n with
  | zero =>
      intro l _hl Q hQ
      obtain ⟨P, hPQ, hPc⟩ := w218945 R S l.last Q hQ
      exact ⟨RelSeries.singleton _ P, rfl, hPQ, hPc⟩
  | succ n ih =>
      intro l hl Q hQ
      obtain ⟨P, hPQ, hPc⟩ := w218945 R S l.last Q hQ
      have w713276 : l.length ≠ 0 := by rw [hl]; exact Nat.succ_ne_zero n
      have hlen : l.eraseLast.length = n := by
        have h1 : l.eraseLast.length = l.length - 1 := RelSeries.eraseLast_length l
        omega
      have hlt : l.eraseLast.last < l.last := RelSeries.eraseLast_last_rel_last l w713276
      have hle : l.eraseLast.last ≤ PrimeSpectrum.comap (algebraMap R S) P := by
        rw [hPc]
        exact le_of_lt hlt
      obtain ⟨l'', w033420, w630672, w120835⟩ := ih l.eraseLast hlen P hle
      have hstrict : l''.last < P := by
        refine lt_of_le_of_ne w630672 ?_
        intro w214820
        rw [w214820, hPc] at w120835
        exact (ne_of_lt hlt) w120835.symm
      refine ⟨l''.snoc P hstrict, ?_, ?_, ?_⟩
      · rw [RelSeries.snoc_length, w033420]
      · rw [RelSeries.last_snoc]
        exact hPQ
      · rw [RelSeries.last_snoc]
        exact hPc

private theorem w182575 (R S : Type u) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] : ringKrullDim R ≤ ringKrullDim S := by
  have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  refine w264619 R S ?_
  intro l
  have w371800 : (IsLocalRing.maximalIdeal S).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal S).isPrime
  let Q : PrimeSpectrum S := ⟨IsLocalRing.maximalIdeal S, w371800⟩
  have w547959 : l.last.asIdeal ≤ (PrimeSpectrum.comap (algebraMap R S) Q).asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal]
    intro a ha
    rw [Ideal.mem_comap]
    have ha' : a ∈ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top l.last.isPrime) ha
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha'
    show (algebraMap R S) a ∈ IsLocalRing.maximalIdeal S
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact ha' (IsLocalHom.map_nonunit a hu)
  obtain ⟨l', hl', -, -⟩ :=
    w755009 R S l.length l rfl Q
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp w547959)
  exact ⟨l', hl'.symm⟩

private theorem w724531 {X Y : Scheme.{u}} (f : Y ⟶ X)
    [AlgebraicGeometry.Smooth f] (y : Y) :
    ringKrullDim (X.presheaf.stalk (f.base y)) ≤ ringKrullDim (Y.presheaf.stalk y) := by
  have w947021 : AlgebraicGeometry.Flat f := inferInstance
  let _ : Algebra ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y) :=
    (Scheme.Hom.stalkMap f y).hom.toAlgebra
  have : Module.Flat ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y) :=
    AlgebraicGeometry.Flat.stalkMap f y
  have : IsLocalHom
      (algebraMap ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (Scheme.Hom.stalkMap f y).hom)
  exact w182575 _ _

theorem w638751 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : Y ⟶ X)
    [AlgebraicGeometry.Smooth f] [AlgebraicGeometry.Surjective f]
    [AlgebraicGeometry.IsLocallyNoetherian Y] :
    topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y := by
  refine w581986 X (topologicalKrullDim ↥Y) ?_
  intro x
  obtain ⟨y, rfl⟩ := f.surjective x
  exact le_trans (w724531 f y)
    (w423255 Y y)

private theorem w679056 {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (f : k →+* K) :
    Function.Surjective (pullback.fst p (w719513 k K f)).base := by
  have hsq := w504609 p (CommRingCat.ofHom f)
  have hS : AlgebraicGeometry.Surjective (w719513 k K f) :=
    w947660.w489979 k K f
  have : AlgebraicGeometry.Surjective (pullback.fst p (w719513 k K f)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Surjective) hsq hS
  exact Scheme.Hom.surjective _

private theorem w841083 {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (hsurj : Function.Surjective (pullback.fst p (Spec.map φ)).base) :
    topologicalKrullDim ↥(pullback p (Spec.map φ)) = topologicalKrullDim ↥X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    w739343 p
  have : AlgebraicGeometry.IsLocallyNoetherian (pullback p (Spec.map φ)) :=
    w739343 (pullback.snd p (Spec.map φ))
  refine le_antisymm ?_ ?_
  · refine w581986 _ _ ?_
    intro y
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := w313078 p ((pullback.fst p (Spec.map φ)).base y)
    obtain ⟨V, -, c', -, hyV, -⟩ := w422447 p φ c y hxU
    exact le_trans
      (w974877 (pullback.snd p (Spec.map φ)) c' y hyV)
      (w522076 p c hU
        ⟨(pullback.fst p (Spec.map φ)).base y, hxU⟩)
  · refine w581986 _ _ ?_
    intro x
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := w313078 p x
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨V, -, c', w440107, hyV, -⟩ := w422447 p φ c y hxU
    exact le_trans (w974877 p c _ hxU)
      (w522076 (pullback.snd p (Spec.map φ)) c' w440107 ⟨y, hyV⟩)

theorem w706242 {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (f : k →+* K) :
    topologicalKrullDim ↥(pullback p (w719513 k K f)) = topologicalKrullDim ↥X :=
  w841083 p (CommRingCat.ofHom f)
    (w679056 p f)

theorem w933046.w927643 (T : w933046.{u}) (hT : T.v225906) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) :
    (T.v288993 L f).dim = T.dim := by
  have : AlgebraicGeometry.Smooth T.w011900 := hT.smooth
  have h : topologicalKrullDim ↥(T.v288993 L f).scheme = topologicalKrullDim ↥T.scheme :=
    w706242 T.w011900 f
  exact w715600 h

end w947660
