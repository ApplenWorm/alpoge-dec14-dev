import Mathlib
import R.M73645
import R.M97060
import R.M62299
import R.M17710

universe u v

open CategoryTheory AlgebraicGeometry

namespace w947660

private theorem w354357 (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    (hle : p ≤ Ideal.under R Q) :
    ∃ P : Ideal S, P ≤ Q ∧ P.IsPrime ∧ Ideal.under R P = p := by
  rcases eq_or_lt_of_le hle with h | h
  · exact ⟨Q, le_rfl, ‹Q.IsPrime›, h.symm⟩
  · obtain ⟨P, hPQ, hP, hlo⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (R := R) Q h
    exact ⟨P, hPQ, hP, hlo.over.symm⟩

private theorem w677292 (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (n : ℕ) :
    ∀ (p : LTSeries (PrimeSpectrum R)), p.length = n →
      ∀ (Q : Ideal S), Q.IsPrime → p.last.asIdeal ≤ Ideal.under R Q →
        ∃ q : LTSeries (PrimeSpectrum S), q.length = n ∧ q.last.asIdeal ≤ Q ∧
          Ideal.under R q.last.asIdeal = p.last.asIdeal := by
  induction n with
  | zero =>
      intro p hp Q hQ hle
      have := hQ
      have : p.last.asIdeal.IsPrime := p.last.isPrime
      obtain ⟨P, hPQ, hP, w563765⟩ := w354357 R S p.last.asIdeal Q hle
      exact ⟨RelSeries.singleton _ ⟨P, hP⟩, rfl, hPQ, w563765⟩
  | succ n ih =>
      intro p hp Q hQ hle
      have := hQ
      have : p.last.asIdeal.IsPrime := p.last.isPrime
      obtain ⟨P, hPQ, hP, w563765⟩ := w354357 R S p.last.asIdeal Q hle
      have hlen : p.length ≠ 0 := by omega
      have hlt : p.eraseLast.last < p.last := p.eraseLast_last_rel_last hlen
      have w714851 : p.eraseLast.last.asIdeal < p.last.asIdeal :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt
      have hlen' : p.eraseLast.length = n := by
        have := RelSeries.eraseLast_length p
        omega
      have hle' : p.eraseLast.last.asIdeal ≤ Ideal.under R P := by
        rw [w563765]
        exact le_of_lt w714851
      obtain ⟨q, w094685, w423175, hq3⟩ := ih p.eraseLast hlen' P hP hle'
      have w713276 : q.last.asIdeal ≠ P := by
        intro h
        rw [h, w563765] at hq3
        exact (ne_of_lt w714851) hq3.symm
      have hrel : q.last < (⟨P, hP⟩ : PrimeSpectrum S) :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (lt_of_le_of_ne w423175 w713276)
      refine ⟨q.snoc ⟨P, hP⟩ hrel, ?_, ?_, ?_⟩
      · rw [RelSeries.snoc_length, w094685]
      · rw [RelSeries.last_snoc]; exact hPQ
      · rw [RelSeries.last_snoc]; exact w563765

private theorem w081796 (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.HasGoingDown R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  have key : ∀ p : LTSeries (PrimeSpectrum R), (p.length : WithBot ℕ∞) ≤ ringKrullDim S := by
    intro p
    have hmax : p.last.asIdeal ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal p.last.isPrime.ne_top
    have hp : p.last.asIdeal ≤ Ideal.under R (IsLocalRing.maximalIdeal S) := by
      intro x hx
      exact map_nonunit (algebraMap R S) x (hmax hx)
    obtain ⟨q, w094685, -, -⟩ :=
      w677292 R S p.length p rfl (IsLocalRing.maximalIdeal S)
        inferInstance hp
    calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := by rw [w094685]
      _ ≤ ringKrullDim S := Order.LTSeries.length_le_krullDim q
  exact iSup_le key

private theorem w112752 (R S : Type*) [CommRing R] [CommRing S] [IsNoetherianRing R]
    [Algebra R S] (I : Ideal R) :
    (Ideal.map (algebraMap R S) I).spanFinrank ≤ I.spanFinrank := by
  obtain ⟨s, hcard, w477261⟩ := Submodule.exists_span_set_card_eq_spanRank I
  have w593733 : Submodule.FG (I : Submodule R R) := IsNoetherian.noetherian I
  have hrank : I.spanRank = (I.spanFinrank : Cardinal) :=
    Submodule.FG.spanRank_eq_spanFinrank w593733
  have hslt : Cardinal.mk s < Cardinal.aleph0 := by
    rw [hcard, hrank]
    exact Cardinal.natCast_lt_aleph0
  have w487726 : Ideal.span s = I := w477261
  have w860493 : Ideal.map (algebraMap R S) I = Ideal.span ((algebraMap R S) '' s) := by
    rw [← w487726, Ideal.map_span]
  have h1 : (Ideal.map (algebraMap R S) I).spanRank ≤ Cardinal.mk ((algebraMap R S) '' s) := by
    rw [w860493]
    exact Submodule.spanRank_span_le_card _
  have h2 := Cardinal.mk_image_le_lift (f := (algebraMap R S : R → S)) (s := s)
  have w216345 : Cardinal.lift.{_, _} (Cardinal.mk s) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mpr hslt
  have h4 : Cardinal.mk ((algebraMap R S) '' s) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mp (lt_of_le_of_lt h2 w216345)
  have h3 : Cardinal.toNat (Cardinal.mk ((algebraMap R S) '' s)) ≤
      Cardinal.toNat (Cardinal.mk s) := by
    have := Cardinal.toNat_le_toNat h2 w216345
    rwa [Cardinal.toNat_lift, Cardinal.toNat_lift] at this
  calc (Ideal.map (algebraMap R S) I).spanFinrank
      = Cardinal.toNat (Ideal.map (algebraMap R S) I).spanRank :=
        Submodule.spanFinrank.eq_def _
    _ ≤ Cardinal.toNat (Cardinal.mk ((algebraMap R S) '' s)) := Cardinal.toNat_le_toNat h1 h4
    _ ≤ Cardinal.toNat (Cardinal.mk s) := h3
    _ = I.spanFinrank := by rw [hcard, ← Submodule.spanFinrank.eq_def]

private theorem w830621 (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    (hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S)) :
    ringKrullDim S ≤ ringKrullDim R := by
  have : IsNoetherianRing R := inferInstance
  have w713276 : IsLocalRing.maximalIdeal S ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  have hh : (IsLocalRing.maximalIdeal S).height ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : ℕ∞) :=
    Ideal.height_le_spanFinrank _ w713276
  have hfr : (IsLocalRing.maximalIdeal S).spanFinrank ≤
      (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hmax]
    exact w112752 R S _
  have hR := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R))
  rw [← hR, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)]
  have h : (IsLocalRing.maximalIdeal S).height ≤ ((IsLocalRing.maximalIdeal R).spanFinrank : ℕ∞) :=
    le_trans hh (Nat.cast_le.mpr hfr)
  exact_mod_cast h

theorem w685818 (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [Module.Flat R S] :
    ringKrullDim S = ringKrullDim R := by
  have : IsLocalRing R := inferInstance
  have : IsNoetherianRing R := inferInstance
  have : Algebra.HasGoingDown R S := inferInstance
  have h1 : ringKrullDim R ≤ ringKrullDim S := w081796 R S
  have hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)).symm
  exact le_antisymm (w830621 R S hmax) h1

theorem w048072 (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [Module.Flat R S] :
    _root_.IsRegularLocalRing S := by
  have : IsLocalRing R := inferInstance
  have : IsNoetherianRing R := inferInstance
  have hdim : ringKrullDim S = ringKrullDim R := w685818 R S
  have hR : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    (isRegularLocalRing_iff R).mp inferInstance
  have hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)).symm
  have h4 : (IsLocalRing.maximalIdeal S).spanFinrank
      ≤ (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hmax]
    exact w112752 R S _
  have hh : (IsLocalRing.maximalIdeal S).height
      ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : ℕ∞) :=
    Ideal.height_le_spanFinrank _ (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  have w399561 : ringKrullDim S ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)]
    exact_mod_cast hh
  refine (isRegularLocalRing_iff S).mpr (le_antisymm ?_ w399561)
  rw [hdim, ← hR]
  exact_mod_cast h4

private theorem w695220 {X : Scheme.{u}} (R : Type u) [CommRing R]
    (hreg : ∀ (p : Ideal R) (hp : p.IsPrime),
      _root_.IsRegularLocalRing (@Localization.AtPrime R _ p hp))
    (e : X ≅ Spec (CommRingCat.of R)) (x : X) :
    _root_.IsRegularLocalRing (X.presheaf.stalk x) := by
  let y : PrimeSpectrum R := e.hom.base x
  have hp : y.asIdeal.IsPrime := y.isPrime
  have h1 : _root_.IsRegularLocalRing (@Localization.AtPrime R _ y.asIdeal hp) :=
    hreg y.asIdeal hp
  have h2 : IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  have e2 : Localization.AtPrime y.asIdeal ≃+* ((Spec.structureSheaf R).presheaf.stalk y) :=
    (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
      ((Spec.structureSheaf R).presheaf.stalk y)).toRingEquiv
  have h3 : _root_.IsRegularLocalRing ((Spec.structureSheaf R).presheaf.stalk y) :=
    IsRegularLocalRing.of_ringEquiv e2
  have h4 : IsIso (e.hom.stalkMap x) := inferInstance
  have w694113 : ((Spec.structureSheaf R).presheaf.stalk y) ≃+* (X.presheaf.stalk x) :=
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  exact IsRegularLocalRing.of_ringEquiv w694113

theorem w260681 (k : Type u) [Field k] (n : Type u) [Finite n]
    (x : AffineSpace n (Spec (CommRingCat.of k))) :
    _root_.IsRegularLocalRing ((AffineSpace n (Spec (CommRingCat.of k))).presheaf.stalk x) :=
  w695220 (MvPolynomial n k)
    (fun p hp => by have := hp; infer_instance)
    (AffineSpace.SpecIso n (CommRingCat.of k)) x

private theorem w671853 {Y Z : Scheme.{u}} (f : Y ⟶ Z) (y : Y)
    (w512847 : _root_.IsRegularLocalRing (Z.presheaf.stalk (f.base y)))
    (w947021 : (f.stalkMap y).hom.Flat)
    (w733962 : (f.stalkMap y).hom.EssFiniteType)
    (hfu : (f.stalkMap y).hom.FormallyUnramified) :
    _root_.IsRegularLocalRing (Y.presheaf.stalk y) := by
  have := w512847
  let _ : Algebra (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) :=
    (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := w947021
  have : Algebra.EssFiniteType (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := w733962
  have : Algebra.FormallyUnramified (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := hfu
  have : IsNoetherianRing (Y.presheaf.stalk y) :=
    Algebra.EssFiniteType.isNoetherianRing
      (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)
  exact w048072
    (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)

private theorem w436084 {X : Scheme.{u}} (U : X.Opens) (y : U)
    (h : _root_.IsRegularLocalRing (U.toScheme.presheaf.stalk y)) :
    _root_.IsRegularLocalRing (X.presheaf.stalk y.1) := by
  have := h
  exact IsRegularLocalRing.of_ringEquiv (U.stalkIso y).commRingCatIsoToRingEquiv

theorem w398629 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    _root_.IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, m, hxU, -, ⟨c⟩⟩ := w313078 p x
  have := c.w790410
  have hreg : _root_.IsRegularLocalRing
      ((w517865 k m).presheaf.stalk (c.map.base (⟨x, hxU⟩ : U))) :=
    w260681 k (ULift.{u} (Fin m)) _
  have h2 : _root_.IsRegularLocalRing (U.toScheme.presheaf.stalk (⟨x, hxU⟩ : U)) :=
    w671853 c.map (⟨x, hxU⟩ : U) hreg
      (AlgebraicGeometry.Flat.stalkMap c.map (⟨x, hxU⟩ : U))
      (AlgebraicGeometry.LocallyOfFiniteType.stalkMap c.map (⟨x, hxU⟩ : U))
      (AlgebraicGeometry.FormallyUnramified.stalkMap c.map (⟨x, hxU⟩ : U))
  exact w436084 U (⟨x, hxU⟩ : U) h2

theorem w120702 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  have : _root_.IsRegularLocalRing (X.presheaf.stalk x) :=
    w398629 p x
  exact IsRegularLocalRing.v951006 _

theorem w002936 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    _root_.IsRegularLocalRing (X.presheaf.stalk x) := by
  have := hp
  exact w398629 p x

theorem w675935 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  have := hp
  exact w120702 p x

theorem w235615 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] :
    IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    have := w120702 p x
    infer_instance
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk X

theorem w555145 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) :
    IsReduced X := by
  have := hp
  exact w235615 p

theorem w628069 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    _root_.IsReduced (X.presheaf.stalk x) := by
  have := w675935 p hp x
  infer_instance

theorem w938103 {k : Type u} [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z : P.IdealSheafData)
    (w512847 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    Scheme.IdealSheafData.vanishingIdeal Z.support = Z := by
  have := w512847
  have : AlgebraicGeometry.IsReduced Z.subscheme := w235615 (Z.subschemeι ≫ p)
  have key : ∀ U : P.affineOpens, (Z.ideal U).radical = Z.ideal U := by
    intro U
    have hq : _root_.IsReduced (Γ(P, U.1) ⧸ Z.ideal U) := by
      have e := (Z.subschemeObjIso U).commRingCatIsoToRingEquiv
      refine ⟨fun x hx => ?_⟩
      obtain ⟨n, hn⟩ := hx
      have h1 : IsNilpotent (e.symm x) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
      have h2 : e.symm x = 0 := h1.eq_zero
      have h3 := congrArg e h2
      simpa using h3
    have w062432 : (Z.ideal U).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).mpr hq
    exact le_antisymm w062432 Ideal.le_radical
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  ext U x
  rw [Scheme.IdealSheafData.radical_ideal, key U]

private theorem w632703 {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (N : ℕ) (M : Ideal S)
    (h : ∃ p : LTSeries (PrimeSpectrum S), p.length = N ∧ p.last.asIdeal = M) :
    ∃ p : LTSeries (PrimeSpectrum R), p.length = N ∧
      p.last.asIdeal = Ideal.comap (e : R →+* S) M := by
  obtain ⟨p, hl, hlast⟩ := h
  have hinj : Function.Injective (Ideal.comap (e : R →+* S)) :=
    Ideal.comap_injective_of_surjective _ e.surjective
  have w387345 : StrictMono fun Q : PrimeSpectrum S => PrimeSpectrum.comap (e : R →+* S) Q := by
    intro x y hxy
    have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    show Ideal.comap (e : R →+* S) x.asIdeal < Ideal.comap (e : R →+* S) y.asIdeal
    exact lt_of_le_of_ne (Ideal.comap_mono h1.le) fun w214820 => h1.ne (hinj w214820)
  refine ⟨LTSeries.map p _ w387345, hl, ?_⟩
  show Ideal.comap (e : R →+* S) p.last.asIdeal = Ideal.comap (e : R →+* S) M
  rw [hlast]

private theorem w573704 {B : Type*} [CommRing B] {I J : Ideal B}
    (h : Ideal.map (Polynomial.C : B →+* Polynomial B) I
      = Ideal.map (Polynomial.C : B →+* Polynomial B) J) : I = J := by
  ext a
  constructor
  · intro ha
    have h1 : (Polynomial.C a) ∈ Ideal.map (Polynomial.C : B →+* Polynomial B) I :=
      Ideal.mem_map_of_mem _ ha
    rw [h] at h1
    have h2 := Ideal.mem_map_C_iff.mp h1 0
    simpa using h2
  · intro ha
    have h1 : (Polynomial.C a) ∈ Ideal.map (Polynomial.C : B →+* Polynomial B) J :=
      Ideal.mem_map_of_mem _ ha
    rw [← h] at h1
    have h2 := Ideal.mem_map_C_iff.mp h1 0
    simpa using h2

private noncomputable def w872505 {B : Type*} [CommRing B] (x : PrimeSpectrum B) :
    PrimeSpectrum (Polynomial B) :=
  ⟨Ideal.map (Polynomial.C : B →+* Polynomial B) x.asIdeal, by
    have := x.isPrime
    exact Ideal.isPrime_map_C_of_isPrime⟩

private theorem w644554 {B : Type*} [CommRing B] :
    StrictMono (w872505 (B := B)) := by
  intro x y hxy
  have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
  refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
  show Ideal.map (Polynomial.C : B →+* Polynomial B) x.asIdeal
      < Ideal.map (Polynomial.C : B →+* Polynomial B) y.asIdeal
  exact lt_of_le_of_ne (Ideal.map_mono h1.le) fun w214820 => h1.ne (w573704 w214820)

private theorem w221992 {B : Type*} [CommRing B] [IsJacobsonRing B] (N : ℕ)
    (hB : ∀ p : Ideal B, p.IsMaximal →
      ∃ q : LTSeries (PrimeSpectrum B), q.length = N ∧ q.last.asIdeal = p)
    (P : Ideal (Polynomial B)) (hP : P.IsMaximal) :
    ∃ q : LTSeries (PrimeSpectrum (Polynomial B)), q.length = N + 1 ∧ q.last.asIdeal = P := by
  have := hP
  have w271331 : (Ideal.comap (Polynomial.C : B →+* Polynomial B) P).IsMaximal :=
    Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  obtain ⟨q, w094685, w423175⟩ := hB _ w271331
  have hmaple : Ideal.map (Polynomial.C : B →+* Polynomial B)
      (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) ≤ P :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have w170527 : Ideal.map (Polynomial.C : B →+* Polynomial B)
      (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) ≠ P := by
    intro w214820
    have hX : (Polynomial.X : Polynomial B) ∉ P := by
      rw [← w214820]
      intro w080721
      have h1 := Ideal.mem_map_C_iff.mp w080721 1
      rw [Polynomial.coeff_X_one] at h1
      exact w271331.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hsup : (1 : Polynomial B) ∈ P ⊔ Ideal.span {(Polynomial.X : Polynomial B)} := by
      by_contra h1
      have w713276 : P ⊔ Ideal.span {(Polynomial.X : Polynomial B)} ≠ ⊤ := by
        intro htop
        apply h1
        rw [htop]
        exact Submodule.mem_top
      have h2 := hP.eq_of_le w713276 le_sup_left
      apply hX
      rw [h2]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    rw [Submodule.mem_sup] at hsup
    obtain ⟨a, ha, b, hb, hab⟩ := hsup
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [← w214820] at ha
    have hc := Ideal.mem_map_C_iff.mp ha 0
    have h0 : a.coeff 0 = 1 := by
      have h2 : (a + Polynomial.X * c).coeff 0 = (1 : Polynomial B).coeff 0 := by rw [hab]
      simpa [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero] using h2
    rw [h0] at hc
    exact w271331.ne_top ((Ideal.eq_top_iff_one _).mpr hc)
  have w070924 : (LTSeries.map q w872505 w644554).last.asIdeal
      = Ideal.map (Polynomial.C : B →+* Polynomial B)
        (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) := by
    show Ideal.map (Polynomial.C : B →+* Polynomial B) q.last.asIdeal = _
    rw [w423175]
  have hlt : (LTSeries.map q w872505 w644554).last
      < (⟨P, hP.isPrime⟩ : PrimeSpectrum (Polynomial B)) := by
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    rw [w070924]
    exact lt_of_le_of_ne hmaple w170527
  have hlen : (LTSeries.map q w872505 w644554).length = N := w094685
  refine ⟨RelSeries.snoc (LTSeries.map q w872505 w644554)
    ⟨P, hP.isPrime⟩ hlt, ?_, ?_⟩
  · rw [RelSeries.snoc_length, hlen]
  · rw [RelSeries.last_snoc]

private theorem w875642 (K : Type u) [Field K] :
    ∀ (N : ℕ) (M : Ideal (MvPolynomial (Fin N) K)), M.IsMaximal →
      ∃ p : LTSeries (PrimeSpectrum (MvPolynomial (Fin N) K)), p.length = N ∧
        p.last.asIdeal = M := by
  intro N
  induction N with
  | zero =>
      intro M hM
      exact ⟨RelSeries.singleton _ ⟨M, hM.isPrime⟩, rfl, rfl⟩
  | succ N ih =>
      intro M hM
      have := hM
      have : IsJacobsonRing (MvPolynomial (Fin N) K) := MvPolynomial.isJacobsonRing
      have E : MvPolynomial (Fin (N + 1)) K ≃+* Polynomial (MvPolynomial (Fin N) K) :=
        (MvPolynomial.finSuccEquiv K N).toRingEquiv
      have hsurj : Function.Surjective
          ((E.symm : Polynomial (MvPolynomial (Fin N) K) →+* MvPolynomial (Fin (N + 1)) K)) :=
        E.symm.surjective
      have w044968 : (Ideal.comap
          ((E.symm : Polynomial (MvPolynomial (Fin N) K) →+* MvPolynomial (Fin (N + 1)) K))
          M).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective _ hsurj
      obtain ⟨q, w094685, w423175⟩ := w221992 N ih _ w044968
      obtain ⟨pp, hp1, hp2⟩ := w632703 E (N + 1) _ ⟨q, w094685, w423175⟩
      refine ⟨pp, hp1, ?_⟩
      have hcomp :
          ((E.symm : Polynomial (MvPolynomial (Fin N) K) →+* MvPolynomial (Fin (N + 1)) K).comp
            (E : MvPolynomial (Fin (N + 1)) K →+* Polynomial (MvPolynomial (Fin N) K)))
            = RingHom.id _ :=
        RingHom.ext fun x => by simp
      rw [hp2, Ideal.comap_comap, hcomp, Ideal.comap_id]

private theorem w535960 (k : Type u) [Field k] (n : Type u) [Finite n]
    (m : Ideal (MvPolynomial n k)) (hm : m.IsMaximal) :
    ∃ p : LTSeries (PrimeSpectrum (MvPolynomial n k)), p.length = Nat.card n ∧
      p.last.asIdeal = m := by
  have := hm
  have E : MvPolynomial n k ≃+* MvPolynomial (Fin (Nat.card n)) k :=
    (MvPolynomial.renameEquiv k (Finite.equivFin n)).toRingEquiv
  have hsurj : Function.Surjective
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k)) :=
    E.symm.surjective
  have w057181 : (Ideal.comap
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k)) m).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hsurj
  obtain ⟨q, w094685, w423175⟩ := w875642 k (Nat.card n) _ w057181
  obtain ⟨pp, hp1, hp2⟩ := w632703 E (Nat.card n) _ ⟨q, w094685, w423175⟩
  refine ⟨pp, hp1, ?_⟩
  have hcomp :
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k).comp
        (E : MvPolynomial n k →+* MvPolynomial (Fin (Nat.card n)) k)) = RingHom.id _ :=
    RingHom.ext fun x => by simp
  rw [hp2, Ideal.comap_comap, hcomp, Ideal.comap_id]

private theorem w383777 {A : Type*} [CommRing A] (m : Ideal A) [m.IsPrime] :
    ringKrullDim (Localization.AtPrime m) ≤ ringKrullDim A := by
  have hinj : Function.Injective
      (Ideal.comap (algebraMap A (Localization.AtPrime m))) := by
    intro I J h
    have hI : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) I) = I :=
      IsLocalization.map_under m.primeCompl (Localization.AtPrime m) I
    have w513829 : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) J) = J :=
      IsLocalization.map_under m.primeCompl (Localization.AtPrime m) J
    have h2 : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) I)
        = Ideal.map (algebraMap A (Localization.AtPrime m))
          (Ideal.comap (algebraMap A (Localization.AtPrime m)) J) := by rw [h]
    rwa [hI, w513829] at h2
  have w387345 : StrictMono fun Q : PrimeSpectrum (Localization.AtPrime m) =>
      PrimeSpectrum.comap (algebraMap A (Localization.AtPrime m)) Q := by
    intro x y hxy
    have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    show Ideal.comap (algebraMap A (Localization.AtPrime m)) x.asIdeal
        < Ideal.comap (algebraMap A (Localization.AtPrime m)) y.asIdeal
    exact lt_of_le_of_ne (Ideal.comap_mono h1.le) fun w214820 => h1.ne (hinj w214820)
  exact Order.krullDim_le_of_strictMono _ w387345

private theorem w853078 {A : Type*} [CommRing A] (m : Ideal A)
    [m.IsPrime] (p : LTSeries (PrimeSpectrum A)) (hlast : p.last.asIdeal = m) :
    (p.length : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime m) := by
  have hle : ∀ i : Fin (p.length + 1), (p.toFun i).asIdeal ≤ m := by
    intro i
    rw [← hlast]
    exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr (p.monotone (Fin.le_last i))
  have hdisj : ∀ i : Fin (p.length + 1),
      Disjoint (m.primeCompl : Set A) (((p.toFun i).asIdeal : Ideal A) : Set A) := by
    intro i
    rw [Set.disjoint_left]
    intro x hx hxI
    exact hx (hle i hxI)
  have hprime : ∀ i : Fin (p.length + 1),
      (Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i).asIdeal).IsPrime := by
    intro i
    exact IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m)
      (p.toFun i).asIdeal (p.toFun i).isPrime (hdisj i)
  have hcomap : ∀ i : Fin (p.length + 1),
      Ideal.comap (algebraMap A (Localization.AtPrime m))
        (Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i).asIdeal)
        = (p.toFun i).asIdeal := by
    intro i
    exact IsLocalization.under_map_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m)
      (p.toFun i).isPrime (hdisj i)
  let r : LTSeries (PrimeSpectrum (Localization.AtPrime m)) :=
    { length := p.length
      toFun := fun i =>
        ⟨Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i).asIdeal, hprime i⟩
      step := fun i => by
        refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
        have h1 : (p.toFun i.castSucc).asIdeal < (p.toFun i.succ).asIdeal :=
          (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (p.step i)
        refine lt_of_le_of_ne (Ideal.map_mono h1.le) ?_
        intro w214820
        have w012235 : Ideal.map (algebraMap A (Localization.AtPrime m))
            (p.toFun i.castSucc).asIdeal
            = Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i.succ).asIdeal := w214820
        apply h1.ne
        rw [← hcomap i.castSucc, ← hcomap i.succ, w012235] }
  exact Order.LTSeries.length_le_krullDim r

theorem w938839 (k : Type u) [Field k] (n : Type u) [Finite n]
    (m : Ideal (MvPolynomial n k)) (hm : m.IsMaximal) :
    m.height = (Nat.card n : ℕ∞) := by
  have := hm
  have := hm.isPrime
  have hdim : ringKrullDim (MvPolynomial n k) = (Nat.card n : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add, ENat.card_eq_coe_natCard n]
    rfl
  obtain ⟨p, w618899, w434783⟩ := w535960 k n m hm
  have h1 : ((m.height : ℕ∞) : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime m) :=
    (IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)).symm
  have w974735 : ringKrullDim (Localization.AtPrime m) ≤ ((Nat.card n : ℕ) : WithBot ℕ∞) := by
    rw [← hdim]
    exact w383777 m
  have w800715 : ((Nat.card n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime m) := by
    have h2 := w853078 m p w434783
    rwa [w618899] at h2
  have hfin : ((m.height : ℕ∞) : WithBot ℕ∞) = ((Nat.card n : ℕ) : WithBot ℕ∞) := by
    rw [h1]
    exact le_antisymm w974735 w800715
  exact_mod_cast hfin

theorem w463232 (k : Type u) [Field k] (n : Type u)
    [Finite n] (m : Ideal (MvPolynomial n k)) (hm : m.IsPrime)
    (hmax : m.IsMaximal) :
    ringKrullDim (@Localization.AtPrime (MvPolynomial n k) _ m hm) = (Nat.card n : WithBot ℕ∞) := by
  have := hm
  have h : ringKrullDim (Localization.AtPrime m) = (m.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
  rw [w938839 k n m hmax] at h
  exact_mod_cast h

private noncomputable def w542398 {Y : Scheme.{u}} (R : CommRingCat.{u}) (e : Y ≅ Spec R) (y : Y) :
    PrimeSpectrum ↥R :=
  e.hom.base y

private theorem w126391 {X : Scheme.{u}} (R : CommRingCat.{u})
    (e : X ≅ Spec R) (x : X) :
    ringKrullDim (X.presheaf.stalk x) =
      ringKrullDim (Localization.AtPrime (w542398 R e x).asIdeal) := by
  let y : PrimeSpectrum ↥R := w542398 R e x
  have hp : y.asIdeal.IsPrime := y.isPrime
  have h2 : IsLocalization.AtPrime ((Spec.structureSheaf ↥R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk ↥R y
  have e2 : Localization.AtPrime y.asIdeal ≃+* ((Spec.structureSheaf ↥R).presheaf.stalk y) :=
    (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
      ((Spec.structureSheaf ↥R).presheaf.stalk y)).toRingEquiv
  have h4 : IsIso (e.hom.stalkMap x) := inferInstance
  have w694113 : ((Spec.structureSheaf ↥R).presheaf.stalk y) ≃+* (X.presheaf.stalk x) :=
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  have a := ringKrullDim_eq_of_ringEquiv e2
  have b := ringKrullDim_eq_of_ringEquiv w694113
  exact (a.trans b).symm

theorem w107437 (k : Type u) [Field k] (n : Type u) [Finite n]
    (x : AffineSpace n (Spec (CommRingCat.of k)))
    (hx : IsClosed ({x} : Set (AffineSpace n (Spec (CommRingCat.of k))))) :
    ringKrullDim ((AffineSpace n (Spec (CommRingCat.of k))).presheaf.stalk x)
      = (Nat.card n : WithBot ℕ∞) := by
  let e := AffineSpace.SpecIso n (CommRingCat.of k)
  have hyc : IsClosed ({w542398 (CommRingCat.of (MvPolynomial n k)) e x} :
      Set (PrimeSpectrum ↥(CommRingCat.of (MvPolynomial n k)))) := by
    have h := (Scheme.homeoOfIso e).isClosedMap {x} hx
    rw [Set.image_singleton] at h
    exact h
  have hmax : (w542398 (CommRingCat.of (MvPolynomial n k)) e x).asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hyc
  rw [w126391 (CommRingCat.of (MvPolynomial n k)) e x]
  exact w463232 k n
    (w542398 (CommRingCat.of (MvPolynomial n k)) e x).asIdeal
    (w542398 (CommRingCat.of (MvPolynomial n k)) e x).isPrime hmax

theorem w944678 (k : Type u) [Field k] (m : ℕ)
    (x : w517865 k m)
    (hx : IsClosed ({x} : Set (w517865 k m))) :
    ringKrullDim ((w517865 k m).presheaf.stalk x) = (m : WithBot ℕ∞) := by
  have h := w107437 k (ULift.{u} (Fin m)) x hx
  have hc : Nat.card (ULift.{u} (Fin m)) = m := by simp [Nat.card_eq_fintype_card]
  rw [hc] at h
  exact h

private theorem w822421 {α : Type*} [TopologicalSpace α]
    {V : Set α} (hVopen : IsOpen V) (w067496 : IsIrreducible V) {T : Set α}
    (hT : T ∈ irreducibleComponents α) {x : α} (hxV : x ∈ V) (w254762 : x ∈ T) : T = closure V := by
  have hsub : T ⊆ closure V := by
    intro y hy
    rw [mem_closure_iff]
    intro o ho hyo
    obtain ⟨z, -, w884877, hzV⟩ := hT.1.2 o V ho hVopen ⟨y, hy, hyo⟩ ⟨x, w254762, hxV⟩
    exact ⟨z, w884877, hzV⟩
  exact le_antisymm hsub (hT.2 w067496.closure hsub)

private theorem w539798 {α : Type*} [TopologicalSpace α]
    (hfin : (irreducibleComponents α).Finite) {T₀ : Set α} (hT₀ : IsIrreducible T₀) {z : α}
    (w461968 : z ∈ T₀) (huniq : ∀ T ∈ irreducibleComponents α, z ∈ T → T = T₀) :
    ∃ W : Set α, IsOpen W ∧ IsIrreducible W ∧ z ∈ W := by
  have w704948 : Set.Finite {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T} :=
    Set.Finite.subset hfin (fun T hT => hT.1)
  have hScl : IsClosed (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T}) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion w704948
      (fun T hT => isClosed_of_mem_irreducibleComponents _ hT.1)
  have w925840 : z ∈ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ := by
    intro hcon
    obtain ⟨T, hTS, w650175⟩ := hcon
    exact hTS.2 w650175
  have w970608 : (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ ⊆ T₀ := by
    intro y hy
    have hc : irreducibleComponent y ∈ irreducibleComponents α :=
      irreducibleComponent_mem_irreducibleComponents y
    have w100591 : z ∈ irreducibleComponent y := by
      by_contra hcon
      exact hy ⟨irreducibleComponent y, ⟨hc, hcon⟩, mem_irreducibleComponent⟩
    rw [← huniq _ hc w100591]
    exact mem_irreducibleComponent
  refine ⟨_, hScl.isOpen_compl, ⟨⟨z, w925840⟩, ?_⟩, w925840⟩
  intro u v hu w573381 hu' hv'
  obtain ⟨a, w437021, hau⟩ := hu'
  obtain ⟨b, w994756, hbv⟩ := hv'
  obtain ⟨c, -, ⟨hcu, w673740⟩, w144612, -⟩ :=
    hT₀.2 (u ∩ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ)
      (v ∩ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ)
      (hu.inter hScl.isOpen_compl) (w573381.inter hScl.isOpen_compl)
      ⟨a, w970608 w437021, hau, w437021⟩ ⟨b, w970608 w994756, hbv, w994756⟩
  exact ⟨c, w673740, hcu, w144612⟩

private theorem w760092 {A : Type u} [CommRing A]
    [IsNoetherianRing A] (P : PrimeSpectrum A) (K : Ideal A) (hK : K.IsPrime)
    (w159613 : ∀ q : Ideal A, q.IsPrime → q ≤ P.asIdeal → K ≤ q) :
    ∃ W : Set (PrimeSpectrum A), IsOpen W ∧ IsIrreducible W ∧ P ∈ W := by
  have w763451 : IsIrreducible (PrimeSpectrum.zeroLocus (K : Set A)) := by
    rw [PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hK.radical]
    exact hK
  have w025237 : P ∈ PrimeSpectrum.zeroLocus (K : Set A) := by
    rw [PrimeSpectrum.mem_zeroLocus]
    exact fun a ha => w159613 P.asIdeal P.isPrime le_rfl ha
  have hcomp : ∀ T ∈ irreducibleComponents (PrimeSpectrum A), P ∈ T →
      T = PrimeSpectrum.zeroLocus (K : Set A) := by
    intro T hT w790002
    have w344921 : IsClosed T := isClosed_of_mem_irreducibleComponents _ hT
    have hq : (PrimeSpectrum.vanishingIdeal T).IsPrime :=
      PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hT.1
    have w971312 : PrimeSpectrum.zeroLocus ((PrimeSpectrum.vanishingIdeal T : Ideal A) : Set A)
        = T := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, w344921.closure_eq]
    have w681560 : PrimeSpectrum.vanishingIdeal T ≤ P.asIdeal := fun a ha =>
      (PrimeSpectrum.mem_vanishingIdeal T a).mp ha P w790002
    have w841292 : K ≤ PrimeSpectrum.vanishingIdeal T := w159613 _ hq w681560
    have w894881 : T ⊆ PrimeSpectrum.zeroLocus (K : Set A) := by
      rw [← w971312]
      exact PrimeSpectrum.zeroLocus_anti_mono (SetLike.coe_subset_coe.mpr w841292)
    exact le_antisymm w894881 (hT.2 w763451 w894881)
  have hfin : (irreducibleComponents (PrimeSpectrum A)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  exact w539798 hfin w763451 w025237 hcomp

private theorem w210487 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (V : X.Opens)
    (hV : IsAffineOpen V) :
    RingHom.FiniteType (CommRingCat.Hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))) := by
  have : IsAffine V.toScheme := hV
  have hfac : V.toScheme.isoSpec.hom ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))
        = V.ι ≫ p := by
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
    simp
  have h3 := congrArg
    (fun f : V.toScheme ⟶ Spec (CommRingCat.of k) => V.toScheme.isoSpec.inv ≫ f) hfac
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h3
  have h2 : AlgebraicGeometry.LocallyOfFiniteType
      (Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))) := by
    rw [h3]
    infer_instance
  exact AlgebraicGeometry.HasRingHomProperty.Spec_iff.mp h2

private theorem w411460 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (V : X.Opens)
    (hV : IsAffineOpen V) : IsNoetherianRing ↥Γ(V.toScheme, ⊤) := by
  have hft := w210487 p V hV
  let _ : Algebra ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤) :=
    (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Scheme.Hom.appTop (V.ι ≫ p))).toAlgebra
  have : Algebra.FiniteType ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤) := hft
  have : IsNoetherianRing ↥(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  exact Algebra.FiniteType.isNoetherianRing ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤)

private theorem w186992 {Y : Scheme.{u}} (R : CommRingCat.{u})
    (e : Y ≅ Spec R) (y : Y) (hdom : IsDomain ↥(Y.presheaf.stalk y)) :
    IsDomain (Localization.AtPrime (w542398 R e y).asIdeal) := by
  have := hdom
  have hp : (w542398 R e y).asIdeal.IsPrime := (w542398 R e y).isPrime
  have h2 : IsLocalization.AtPrime
      ((Spec.structureSheaf ↥R).presheaf.stalk (w542398 R e y))
      (w542398 R e y).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk ↥R (w542398 R e y)
  have e2 : Localization.AtPrime (w542398 R e y).asIdeal ≃+*
      ((Spec.structureSheaf ↥R).presheaf.stalk (w542398 R e y)) :=
    (IsLocalization.algEquiv (w542398 R e y).asIdeal.primeCompl
      (Localization.AtPrime (w542398 R e y).asIdeal)
      ((Spec.structureSheaf ↥R).presheaf.stalk (w542398 R e y))).toRingEquiv
  have h4 : IsIso (e.hom.stalkMap y) := inferInstance
  have w694113 : ((Spec.structureSheaf ↥R).presheaf.stalk (w542398 R e y)) ≃+*
      ↥(Y.presheaf.stalk y) :=
    (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
  exact (e2.trans w694113).toMulEquiv.isDomain _

private theorem w588356 {Y : Scheme.{u}} (R : CommRingCat.{u})
    [IsNoetherianRing ↥R] (e : Y ≅ Spec R) (y : Y)
    (hdom : IsDomain ↥(Y.presheaf.stalk y)) :
    ∃ V : Set Y, IsOpen V ∧ IsIrreducible V ∧ y ∈ V := by
  have hPp : (w542398 R e y).asIdeal.IsPrime := (w542398 R e y).isPrime
  have w354057 : IsDomain (Localization.AtPrime (w542398 R e y).asIdeal) :=
    w186992 R e y hdom
  have hbot : (⊥ : Ideal (Localization.AtPrime (w542398 R e y).asIdeal)).IsPrime :=
    Ideal.isPrime_bot
  have w344882 : (Ideal.comap
      (algebraMap ↥R (Localization.AtPrime (w542398 R e y).asIdeal))
      (⊥ : Ideal (Localization.AtPrime (w542398 R e y).asIdeal))).IsPrime :=
    Ideal.comap_isPrime _ _
  have w159613 : ∀ q : Ideal ↥R, q.IsPrime → q ≤ (w542398 R e y).asIdeal →
      Ideal.comap (algebraMap ↥R (Localization.AtPrime (w542398 R e y).asIdeal))
        (⊥ : Ideal (Localization.AtPrime (w542398 R e y).asIdeal)) ≤ q := by
    intro q hq w681560 a ha
    have h0 : algebraMap ↥R (Localization.AtPrime (w542398 R e y).asIdeal) a = 0 := by
      simpa [Ideal.mem_comap, Submodule.mem_bot] using ha
    have h1 : algebraMap ↥R (Localization.AtPrime (w542398 R e y).asIdeal) a
        = algebraMap ↥R (Localization.AtPrime (w542398 R e y).asIdeal) 0 := by
      rw [h0, map_zero]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists
      (w542398 R e y).asIdeal.primeCompl
      (Localization.AtPrime (w542398 R e y).asIdeal)).mp h1
    rw [mul_zero] at hc
    have hmem : (c : ↥R) * a ∈ q := by
      rw [hc]
      exact q.zero_mem
    rcases hq.mem_or_mem hmem with h | h
    · exact absurd (w681560 h) c.2
    · exact h
  obtain ⟨W, w692410, w424672, w755951⟩ :=
    w760092 (w542398 R e y)
      (Ideal.comap (algebraMap ↥R (Localization.AtPrime (w542398 R e y).asIdeal))
        (⊥ : Ideal (Localization.AtPrime (w542398 R e y).asIdeal))) w344882 w159613
  refine ⟨(Scheme.homeoOfIso e).symm '' W,
    (Scheme.homeoOfIso e).symm.isOpenMap W w692410,
    w424672.image _ (Scheme.homeoOfIso e).symm.continuous.continuousOn,
    ⟨w542398 R e y, w755951, (Scheme.homeoOfIso e).symm_apply_apply y⟩⟩

private theorem w600553 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V := by
  obtain ⟨U, hxU, hU'⟩ := Scheme.w907608 x
  have : IsAffine U.toScheme := hU'
  have w298583 : IsNoetherianRing ↥Γ(U.toScheme, ⊤) := w411460 p U hU'
  have w090659 : IsDomain ↥(X.presheaf.stalk x) := w120702 p x
  have w251133 : IsDomain ↥(U.toScheme.presheaf.stalk (⟨x, hxU⟩ : U)) :=
    (U.stalkIso (⟨x, hxU⟩ : U)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  obtain ⟨V, hVopen, w067496, hyV⟩ :=
    w588356 Γ(U.toScheme, ⊤) U.toScheme.isoSpec
      (⟨x, hxU⟩ : U) w251133
  have w423963 := U.ι.isOpenEmbedding
  exact ⟨U.ι.base '' V, w423963.isOpenMap V hVopen,
    w067496.image _ w423963.continuous.continuousOn, ⟨(⟨x, hxU⟩ : U), hyV, rfl⟩⟩

theorem w139129 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T T' : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) (hT' : T' ∈ irreducibleComponents ↥X)
    {x : ↥X} (hx : x ∈ T) (hx' : x ∈ T') : T = T' := by
  have := hp
  obtain ⟨V, hVopen, w067496, hxV⟩ := w600553 p x
  rw [w822421 hVopen w067496 hT hxV hx,
    w822421 hVopen w067496 hT' hxV hx']

theorem w199457 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsClopen T := by
  have := hp
  have hclosed : IsClosed T := isClosed_of_mem_irreducibleComponents _ hT
  have hopen : IsOpen T := by
    rw [isOpen_iff_forall_mem_open]
    intro z w650175
    obtain ⟨W, w692410, w424672, w925840⟩ := w600553 p z
    refine ⟨W, ?_, w692410, w925840⟩
    rw [w822421 w692410 w424672 hT w925840 w650175]
    exact subset_closure
  exact ⟨hclosed, hopen⟩

theorem w414535 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsClosed T :=
  (w199457 p hp hT).isClosed

theorem w607757 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsOpen T :=
  (w199457 p hp hT).isOpen

end w947660
