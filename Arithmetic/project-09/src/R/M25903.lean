import Mathlib
import R.M61719
import R.M86516
import R.M97060
import R.M29553
import R.M91027
import R.M49707
import R.M01475
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w899520 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : w933046.{u} :=
  w933046.mk k X p I 1 E

@[simp] theorem w682872 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (w899520 k X p I E).base = k := rfl

@[simp] theorem w968612 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (w899520 k X p I E).scheme = X := rfl

@[simp] theorem w080980 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (w899520 k X p I E).w011900 = p := rfl

@[simp] theorem w117221 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (w899520 k X p I E).ideal = I := rfl

@[simp] theorem w849341 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (w899520 k X p I E).mult = 1 := rfl

@[simp] theorem w091920 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (w899520 k X p I E).boundary = E := rfl

@[simp] theorem w345824 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (w899520 k X p I E).dim = w217395 X := rfl

theorem w428742 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X) :
    (w899520 k X p I E).w140027 Y q h
      = w899520 k Y q (I.comap h) (E.map fun D => D.comap h) := rfl

theorem w490135 (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : w378854 I)
    (E : List X.IdealSheafData) (hE : w059955 p E) :
    (w899520 k X p I E).v225906 where
  charZero := inferInstanceAs (CharZero k)
  w921582 := inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p)
  w388907 := hI
  one_le_mult := le_refl 1
  w004176 := inferInstanceAs (AlgebraicGeometry.QuasiCompact p)
  smooth := inferInstanceAs (AlgebraicGeometry.Smooth p)
  w240350 := hE

def w603051 : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData)
    [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] (J : X.IdealSheafData),
    (↑Z.support : Set ↥X) ⊆ (↑J.support : Set ↥X) → J ≤ Z

namespace w696434

def w043250 (B : w696434.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : w570236 p I 1 E :=
  (B.w022994 (w217395 X)).w899051 (w899520 k X p I E)

theorem w326102 (B : w696434.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    B.w043250 k X p I E
      = (B.w022994 (w217395 X)).w899051 (w899520 k X p I E) := rfl

end w696434

def w690946 (B : w696434.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (j : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion j],
    j ≫ p' = p →
    ∀ (c : ℕ), 1 ≤ c → w626325 p' j c →
    ∀ (I : X.IdealSheafData), w378854 I →
      w378854 (w896909 j I) →
      w059955 p ([] : List X.IdealSheafData) →
      w059955 p' ([] : List X'.IdealSheafData) →
      w974216 j (B.w043250 k X p I []).tow129261
        (B.w043250 k X' p' (w896909 j I) []).tow129261

namespace w696434

private theorem w778283 (B : w696434.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) {N : ℕ} (h : w217395 X ≤ N) :
    (B.w043250 k X p I E).tow129261
      = ((B.w022994 N).w899051 (w899520 k X p I E)).tow129261 := by
  have hs : (B.w022994 (w217395 X)).w899051 (w899520 k X p I E)
      = (B.w022994 N).w899051 (w899520 k X p I E) :=
    (B.w732189 h (w899520 k X p I E)
      (le_of_eq (w345824 k X p I E))).symm
  exact congrArg (fun s : (w899520 k X p I E).v623521 => s.tow129261) hs

theorem w282552 (B : w696434.{u}) (w062432 : w603051.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (_hI : w378854 I)
    (E : List X.IdealSheafData) (w800076 : w059955 p E) :
    w076838 (B.w043250 k X p I E) := by
  intro i hi J w513829
  have w387345 : AlgebraicGeometry.Smooth
      (((B.w043250 k X p I E).center i).subschemeι ≫ (B.w043250 k X p I E).w468724 i) := by
    rw [w570236.w636240]
    exact (B.w043250 k X p I E).w402044 i hi
  exact w062432 k ((B.w043250 k X p I E).v482225 i) ((B.w043250 k X p I E).w468724 i)
    ((B.w043250 k X p I E).center i) J w513829

def w785214 (B : w696434.{u}) (w062432 : w603051.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : w378854 I)
    (E : List X.IdealSheafData) (hE : w059955 p E) : w165114 p I E :=
  (B.w043250 k X p I E).w134221 (B.w282552 w062432 k X p I hI E hE)

def w111803 (B : w696434.{u}) (w062432 : w603051.{u}) :
    w940945.{u} :=
  fun k w919495 w494898 X p ism w387650 w415705 I hI E hE =>
    @w785214 B w062432 k w919495 w494898 X p ism w387650 w415705 I hI E hE

theorem w874941 (B : w696434.{u}) (w062432 : w603051.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : w378854 I)
    (E : List X.IdealSheafData) (hE : w059955 p E) :
    (B.w111803 w062432 k X p I hI E hE).tow129261
      = (B.w043250 k X p I E).tow129261 :=
  w570236.w083339 (B.w043250 k X p I E)
    (B.w282552 w062432 k X p I hI E hE)

theorem w541233 (B : w696434.{u}) (w062432 : w603051.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : w378854 I)
    (E : List X.IdealSheafData) (hE : w059955 p E) :
    (B.w111803 w062432 k X p I hI E hE).w160347
      = (B.w043250 k X p I E).w160347 :=
  w570236.w709319 (B.w043250 k X p I E)
    (B.w282552 w062432 k X p I hI E hE)

private theorem w211354 (B : w696434.{u}) (hB : B.w089194)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : w378854 I)
    (E : List X.IdealSheafData) (hE : w059955 p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (hφ : φ ≫ p = p')
    (hI' : w378854 (I.comap φ))
    (w745764 : w059955 p' (E.map fun D => D.comap φ)) :
    w543961 φ
      (B.w043250 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).tow129261
      (B.w043250 k X p I E).tow129261 := by
  have hV := w490135 k X p I hI E hE
  have hV' := w490135 k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) w745764
  have w769764 : (w899520 k X p I E).dim ≤ max (w217395 X) (w217395 X') :=
    le_max_left _ _
  have w768970 : (w899520 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (w217395 X) (w217395 X') := le_max_right _ _
  rw [B.w778283 k X p I E (le_max_left (w217395 X) (w217395 X')),
    B.w778283 k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (w217395 X) (w217395 X'))]
  exact @w715467.w377132
    (fun d => d ≤ max (w217395 X) (w217395 X'))
    ((B.w022994 (max (w217395 X) (w217395 X'))).w899051)
    ((B.w022994 (max (w217395 X) (w217395 X'))).w196899)
    (B.w254489 hB (max (w217395 X) (w217395 X')))
    (w899520 k X p I E) hV w769764 X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ)) hφ hV' w768970

private theorem w567693 (B : w696434.{u}) (hB : B.w089194)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : w378854 I)
    (E : List X.IdealSheafData) (hE : w059955 p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
    (hφ : φ ≫ p = p')
    (hI' : w378854 (I.comap φ))
    (w745764 : w059955 p' (E.map fun D => D.comap φ)) :
    w095652 φ
      (B.w043250 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).tow129261
      (B.w043250 k X p I E).tow129261 := by
  have hV := w490135 k X p I hI E hE
  have hV' := w490135 k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) w745764
  have w769764 : (w899520 k X p I E).dim ≤ max (w217395 X) (w217395 X') :=
    le_max_left _ _
  have w768970 : (w899520 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (w217395 X) (w217395 X') := le_max_right _ _
  rw [B.w778283 k X p I E (le_max_left (w217395 X) (w217395 X')),
    B.w778283 k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (w217395 X) (w217395 X'))]
  exact @w715467.w025229
    (fun d => d ≤ max (w217395 X) (w217395 X'))
    ((B.w022994 (max (w217395 X) (w217395 X'))).w899051)
    ((B.w022994 (max (w217395 X) (w217395 X'))).w196899)
    (B.w254489 hB (max (w217395 X) (w217395 X')))
    (w899520 k X p I E) hV w769764 X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ))
    (inferInstanceAs (AlgebraicGeometry.Surjective φ)) hφ hV' w768970

private theorem w001157 (B : w696434.{u}) (hB : B.w089194)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : w378854 I)
    (E : List X.IdealSheafData) (hE : w059955 p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (w719513 k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (w719513 k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (w719513 k K f))]
    (hI' : w378854
      (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f))))
    (w745764 : w059955 (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))) :
    w543961 (CategoryTheory.Limits.pullback.fst p (w719513 k K f))
      (B.w043250 K (CategoryTheory.Limits.pullback p (w719513 k K f))
        (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))).tow129261
      (B.w043250 k X p I E).tow129261 := by
  have hV := w490135 k X p I hI E hE
  have hV' := w490135 K (CategoryTheory.Limits.pullback p (w719513 k K f))
    (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f))) w745764
  have w769764 : (w899520 k X p I E).dim
      ≤ max (w217395 X)
        (w217395 (CategoryTheory.Limits.pullback p (w719513 k K f))) :=
    le_max_left _ _
  have w768970 : (w899520 K (CategoryTheory.Limits.pullback p (w719513 k K f))
      (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))).dim
      ≤ max (w217395 X)
        (w217395 (CategoryTheory.Limits.pullback p (w719513 k K f))) :=
    le_max_right _ _
  rw [B.w778283 k X p I E
      (le_max_left (w217395 X)
        (w217395 (CategoryTheory.Limits.pullback p (w719513 k K f)))),
    B.w778283 K (CategoryTheory.Limits.pullback p (w719513 k K f))
      (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))
      (le_max_right (w217395 X)
        (w217395 (CategoryTheory.Limits.pullback p (w719513 k K f))))]
  exact (B.w254489 hB
      (max (w217395 X)
        (w217395 (CategoryTheory.Limits.pullback p (w719513 k K f))))).w215749
    (w899520 k X p I E) hV w769764 K f hV' w768970

private theorem w072534 (B : w696434.{u}) (hB : B.w089194)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : w378854 I)
    (E : List X.IdealSheafData) (hE : w059955 p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (w719513 k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (w719513 k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (w719513 k K f))]
    (hI' : w378854
      (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f))))
    (w745764 : w059955 (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))) :
    w095652 (CategoryTheory.Limits.pullback.fst p (w719513 k K f))
      (B.w043250 K (CategoryTheory.Limits.pullback p (w719513 k K f))
        (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))).tow129261
      (B.w043250 k X p I E).tow129261 := by
  have hV := w490135 k X p I hI E hE
  have hV' := w490135 K (CategoryTheory.Limits.pullback p (w719513 k K f))
    (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f))) w745764
  have w769764 : (w899520 k X p I E).dim
      ≤ max (w217395 X)
        (w217395 (CategoryTheory.Limits.pullback p (w719513 k K f))) :=
    le_max_left _ _
  have w768970 : (w899520 K (CategoryTheory.Limits.pullback p (w719513 k K f))
      (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))).dim
      ≤ max (w217395 X)
        (w217395 (CategoryTheory.Limits.pullback p (w719513 k K f))) :=
    le_max_right _ _
  rw [B.w778283 k X p I E
      (le_max_left (w217395 X)
        (w217395 (CategoryTheory.Limits.pullback p (w719513 k K f)))),
    B.w778283 K (CategoryTheory.Limits.pullback p (w719513 k K f))
      (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f)))
      (le_max_right (w217395 X)
        (w217395 (CategoryTheory.Limits.pullback p (w719513 k K f))))]
  exact (B.w254489 hB
      (max (w217395 X)
        (w217395 (CategoryTheory.Limits.pullback p
          (w719513 k K f))))).w503202
    (w899520 k X p I E) hV w769764 K f hV' w768970

private theorem w866149 (B : w696434.{u}) (hB : B.w089194)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : w378854 I)
    (E : List X.IdealSheafData) (hE : w059955 p E) :
    (B.w043250 k X p I E).w160347 = ⊤ := by
  have hV := w490135 k X p I hI E hE
  have hP : (w899520 k X p I E).dim ≤ w217395 X := le_refl _
  have hres : w570236.w814892 (B.w043250 k X p I E) :=
    (B.w254489 hB (w217395 X)).w127779 (w899520 k X p I E) hV hP
  have h1 : w947660.w185976 (B.w043250 k X p I E).w160347 1 = ∅ :=
    (w570236.w643998 (B.w043250 k X p I E)).mp hres
  apply (AlgebraicGeometry.Scheme.IdealSheafData.w241542 _).mpr
  apply Set.eq_empty_of_subset_empty
  intro x hx
  have hx' : x ∈ w947660.w185976 (B.w043250 k X p I E).w160347 1 :=
    (w344998 (B.w043250 k X p I E).w160347 x).mpr hx
  rw [h1] at hx'
  exact hx'

theorem w620605 (B : w696434.{u}) (hB : B.w089194)
    (w062432 : w603051.{u}) (w246726 : w690946.{u} B) :
    w969571 (B.w111803 w062432) where
  pushforward := by
    intro k _ _ S X pS p _ _ _ _ _ _ j _ w070888 c hc hcc I hI hIX w695223 w669738
    rw [B.w874941 w062432 k S pS I hI [] w695223,
      B.w874941 w062432 k X p (w896909 j I) hIX [] w669738]
    exact w246726 k S X pS p j w070888 c hc hcc I hI hIX w695223 w669738
  base_change := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' w745764
    rw [B.w874941 w062432 K
        (CategoryTheory.Limits.pullback p (w719513 k K f))
        (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f))) w745764,
      B.w874941 w062432 k X p I hI E hE]
    exact B.w001157 hB k X p I hI E hE K f hI' w745764
  w921036 := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' w745764
    rw [B.w874941 w062432 K
        (CategoryTheory.Limits.pullback p (w719513 k K f))
        (CategoryTheory.Limits.pullback.snd p (w719513 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (w719513 k K f))) w745764,
      B.w874941 w062432 k X p I hI E hE]
    exact B.w072534 hB k X p I hI E hE K f hI' w745764
  w666222 := by
    intro k _ _ X p _ _ _ I hI E hE
    rw [B.w541233 w062432 k X p I hI E hE]
    exact B.w866149 hB k X p I hI E hE
  w903435 := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ hφ hI' w745764
    rw [B.w874941 w062432 k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) w745764,
      B.w874941 w062432 k X p I hI E hE]
    exact B.w211354 hB k X p I hI E hE X' p' φ hφ hI' w745764
  w534293 := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ _ hφ hI' w745764
    rw [B.w874941 w062432 k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) w745764,
      B.w874941 w062432 k X p I hI E hE]
    exact B.w567693 hB k X p I hI E hE X' p' φ hφ hI' w745764

end w696434

end w947660
