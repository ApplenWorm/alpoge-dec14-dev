import Mathlib
import R.M61719
import R.M86516
import R.M97060
import R.M19847
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

abbrev w940945 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData), w378854 I →
      ∀ E : List X.IdealSheafData, w059955 p E → w165114 p I E

abbrev w719513 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom f)

theorem w754407 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    w719513 k K f = Spec.map (CommRingCat.ofHom f) := rfl

instance w489979 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Surjective (w719513 k K f) := by
  have hk : Subsingleton (PrimeSpectrum k) := by
    refine ⟨fun x y => ?_⟩
    have hx : x.asIdeal = ⊥ := x.asIdeal.eq_bot_or_top.resolve_right x.isPrime.ne_top
    have hy : y.asIdeal = ⊥ := y.asIdeal.eq_bot_or_top.resolve_right y.isPrime.ne_top
    exact PrimeSpectrum.ext (hx.trans hy.symm)
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum K) := inferInstance
  refine ⟨fun y => ⟨x, ?_⟩⟩
  exact Subsingleton.elim (α := PrimeSpectrum k) _ _

instance w646006 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Flat (w719513 k K f) := by
  show Flat (Spec.map (CommRingCat.ofHom f))
  let _inst : Algebra k K := f.toAlgebra
  have w947021 : Module.Flat k K := inferInstance
  have hf : RingHom.Flat (CommRingCat.ofHom f).hom := w947021
  exact HasRingHomProperty.Spec_iff.mpr hf

structure w969571 (A : w940945.{u}) : Prop where
  pushforward :
    ∀ (k : Type u) [Field k] [CharZero k] (S X : Scheme.{u})
      (pS : S ⟶ Spec (CommRingCat.of k)) (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth pS] [AlgebraicGeometry.LocallyOfFiniteType pS]
      [AlgebraicGeometry.QuasiCompact pS]
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (j : S ⟶ X) [IsClosedImmersion j] (_ : j ≫ p = pS)
      (c : ℕ) (_ : 1 ≤ c) (_ : w626325 p j c)
      (I : S.IdealSheafData) (hI : w378854 I)
      (hIX : w378854 (w896909 j I))
      (w695223 : w059955 pS ([] : List S.IdealSheafData))
      (w669738 : w059955 p ([] : List X.IdealSheafData)),
      w974216 j (A k S pS I hI [] w695223).tow129261
        (A k X p (w896909 j I) hIX [] w669738).tow129261
  base_change :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : w378854 I)
      (E : List X.IdealSheafData) (hE : w059955 p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (w719513 k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (w719513 k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (w719513 k K f))]
      (hI' : w378854 (I.comap (pullback.fst p (w719513 k K f))))
      (w745764 : w059955 (pullback.snd p (w719513 k K f))
        (E.map fun D => D.comap (pullback.fst p (w719513 k K f)))),
      w543961 (pullback.fst p (w719513 k K f))
        (A K (pullback p (w719513 k K f)) (pullback.snd p (w719513 k K f))
          (I.comap (pullback.fst p (w719513 k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (w719513 k K f))) w745764).tow129261
        (A k X p I hI E hE).tow129261
  w921036 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : w378854 I)
      (E : List X.IdealSheafData) (hE : w059955 p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (w719513 k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (w719513 k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (w719513 k K f))]
      (hI' : w378854 (I.comap (pullback.fst p (w719513 k K f))))
      (w745764 : w059955 (pullback.snd p (w719513 k K f))
        (E.map fun D => D.comap (pullback.fst p (w719513 k K f)))),
      w095652 (pullback.fst p (w719513 k K f))
        (A K (pullback p (w719513 k K f)) (pullback.snd p (w719513 k K f))
          (I.comap (pullback.fst p (w719513 k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (w719513 k K f))) w745764).tow129261
        (A k X p I hI E hE).tow129261
  w666222 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : w378854 I)
      (E : List X.IdealSheafData) (hE : w059955 p E),
      (A k X p I hI E hE).w160347 = ⊤
  w903435 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : w378854 I)
      (E : List X.IdealSheafData) (hE : w059955 p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (_ : φ ≫ p = p')
      (hI' : w378854 (I.comap φ))
      (w745764 : w059955 p' (E.map fun D => D.comap φ)),
      w543961 φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) w745764).tow129261
        (A k X p I hI E hE).tow129261
  w534293 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : w378854 I)
      (E : List X.IdealSheafData) (hE : w059955 p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
      (_ : φ ≫ p = p')
      (hI' : w378854 (I.comap φ))
      (w745764 : w059955 p' (E.map fun D => D.comap φ)),
      w095652 φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) w745764).tow129261
        (A k X p I hI E hE).tow129261

namespace w969571

theorem w127779 {A : w940945.{u}} (h : w969571 A)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : w378854 I)
    (E : List X.IdealSheafData) (hE : w059955 p E) :
    (A k X p I hI E hE).w814892 :=
  (w165114.w643998 _).mpr (h.w666222 k X p I hI E hE)

end w969571

end w947660
