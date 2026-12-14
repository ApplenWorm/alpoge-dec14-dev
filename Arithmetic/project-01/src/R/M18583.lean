import Mathlib
import R.M30114
import R.M61719
import R.M97060
import R.M88821
import R.M22456
import R.M21731
import R.M04576
import R.M28136
import R.M56705
import R.M88715
import R.M43824
import R.M84508
import R.M78985
import R.M42896
import R.M16510
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w326952 (E : w874185.{u}) (C : w092118.{u})
    (hinv : E.w991394) (w020331 : E.w021296)
    (w031074 : E.w246880)
    (hS : w467790.{u}) (w387345 : w650846.{u})
    (w937731 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → w059955 q [])
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) (w119351 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    [AlgebraicGeometry.LocallyOfFiniteType w119351] [AlgebraicGeometry.QuasiCompact w119351]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ w864074 = w119351) :
    w543961 u (E k V w119351 (C.w996693 k V w119351)) (E k Y w864074 (C.w996693 k Y w864074)) := by
  obtain ⟨V'', w343725, c, w475486, w295960, w255562, w909584, w502437, w472912, w363797,
      ⟨G', f, w405338, w447002, hfcomp, w938446⟩, ⟨H', g, w109253, w141420, w421063, w228934⟩⟩ :=
    w466792 hS w387345 k (fun A q hq => w937731 k A q hq)
      Y V w864074 w119351 (C.w996693 k Y w864074) (C.w063158 k Y w864074) (C.w996693 k V w119351) (C.w063158 k V w119351) u r hu
  have := w475486
  have := w295960
  have := w255562
  have := w909584
  have := w502437
  have := w472912
  have := w447002
  have := w141420
  have : AlgebraicGeometry.Smooth u := AlgebraicGeometry.SmoothOfRelativeDimension.smooth r u
  have : AlgebraicGeometry.Flat u := inferInstance
  have : AlgebraicGeometry.Flat c := inferInstance
  have s1 : w543961 (c ≫ u) (E k V'' w343725 G') (E k Y w864074 (C.w996693 k Y w864074)) :=
    w020331 k Y V'' w864074 w343725 (C.w996693 k Y w864074) G' f (c ≫ u) hfcomp w938446
  have s2 : w543961 c (E k V'' w343725 H') (E k V w119351 (C.w996693 k V w119351)) :=
    w020331 k V V'' w119351 w343725 (C.w996693 k V w119351) H' g c w421063 w228934
  have heq : (E k V'' w343725 G').v472058 (E k V'' w343725 H') :=
    hinv k V'' w343725 G' H' w405338.some w109253.some
  have s2' : w095652 c (E k V'' w343725 H') (E k V w119351 (C.w996693 k V w119351)) :=
    s2.w690804
      (fun i hi => w031074 k V w119351 (C.w996693 k V w119351) i hi)
  have w955620 : w095652 u ((E k Y w864074 (C.w996693 k Y w864074)).w254409 u)
      (E k Y w864074 (C.w996693 k Y w864074)) :=
    w804897 (E k Y w864074 (C.w996693 k Y w864074)) u
  have hB' : w543961 u ((E k Y w864074 (C.w996693 k Y w864074)).w254409 u).w284677
      (E k Y w864074 (C.w996693 k Y w864074)) := w955620.w460277
  have w190810 : w095652 c
      ((((E k Y w864074 (C.w996693 k Y w864074)).w254409 u).w284677).w254409 c)
      (((E k Y w864074 (C.w996693 k Y w864074)).w254409 u).w284677) :=
    w804897
      (((E k Y w864074 (C.w996693 k Y w864074)).w254409 u).w284677) c
  have hC : w543961 (c ≫ u)
      ((((E k Y w864074 (C.w996693 k Y w864074)).w254409 u).w284677).w254409 c)
      (E k Y w864074 (C.w996693 k Y w864074)) := hB'.w346064 w190810
  have heq2 : (E k V'' w343725 G').v472058
      ((((E k Y w864074 (C.w996693 k Y w864074)).w254409 u).w284677).w254409 c) := s1.v831783 hC
  have hdesc : (E k V w119351 (C.w996693 k V w119351)).v472058
      (((E k Y w864074 (C.w996693 k Y w864074)).w254409 u).w284677) :=
    w095652.v478784 s2' w190810 (heq.symm.trans heq2)
  exact hB'.v230986 hdesc.symm

theorem w610215 (E : w874185.{u})
    (C : w092118.{u})
    (hinv : E.w991394) (w020331 : E.w021296)
    (w031074 : E.w246880)
    (hS : w467790.{u}) (w387345 : w650846.{u})
    (w937731 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → w059955 q []) :
    w999828 (E.w428356 C.w996693) := by
  intro k _ _ Y V w864074 w119351 _ _ _ _ _ _ _ _ φ _ hφ
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  exact w326952 E C hinv w020331 w031074 hS w387345 w937731 k Y V w864074 w119351
    φ 0 hφ

theorem w174157 (E : w874185.{u})
    (C : w092118.{u})
    (hinv : E.w991394) (w020331 : E.w021296)
    (w031074 : E.w246880)
    (hS : w467790.{u}) (w387345 : w650846.{u})
    (w937731 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → w059955 q []) :
    w406678 (E.w428356 C.w996693) := by
  intro k _ _ Y W w864074 w518100 _ _ _ _ _ _ _ _ φ _ hφ hsurj
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  have : AlgebraicGeometry.Surjective φ := ⟨hsurj⟩
  have hpb : w543961 φ (E k W w518100 (C.w996693 k W w518100)) (E k Y w864074 (C.w996693 k Y w864074)) :=
    w326952 E C hinv w020331 w031074 hS w387345 w937731 k Y W w864074 w518100
      φ 0 hφ
  exact hpb.w690804
    (fun i hi => w031074 k Y w864074 (C.w996693 k Y w864074) i hi)

end w947660

end
