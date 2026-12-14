import Mathlib
import R.M21731

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

structure w895502 {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} {w119351 : V ⟶ Spec (CommRingCat.of k)}
    (G : w716446 k Y w864074) (H : w716446 k V w119351) (u : V ⟶ Y) (y : ↥V) where
  func : Γ(H.w210473, ⊤)
  mem_domain : y ∈ (H.emb ⁻¹ᵁ H.w210473.basicOpen func)
  w210473 : Scheme.{u}
  w398194 : w210473 ⟶ Spec (CommRingCat.of k)
  w517248 : AlgebraicGeometry.IsAffine w210473
  w351380 : AlgebraicGeometry.Smooth w398194
  w480141 : AlgebraicGeometry.LocallyOfFiniteType w398194
  w874195 : AlgebraicGeometry.QuasiCompact w398194
  w507278 : w210473 ⟶ G.w210473
  w048020 : AlgebraicGeometry.Smooth w507278
  comp_eq : w507278 ≫ G.w398194 = w398194
  w729444 : (H.emb ⁻¹ᵁ H.w210473.basicOpen func).toScheme ⟶ w210473
  w824873 : AlgebraicGeometry.IsClosedImmersion w729444
  isPullback :
    CategoryTheory.IsPullback w729444 ((H.emb ⁻¹ᵁ H.w210473.basicOpen func).ι ≫ u) w507278
      G.emb

namespace w895502

variable {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} {w119351 : V ⟶ Spec (CommRingCat.of k)}
  {G : w716446 k Y w864074} {H : w716446 k V w119351} {u : V ⟶ Y} {y : ↥V}

abbrev w748910 (C : w895502 G H u y) : V.Opens :=
  H.emb ⁻¹ᵁ H.w210473.basicOpen C.func

instance w806859 (C : w895502 G H u y) :
    AlgebraicGeometry.IsAffine C.w210473 := C.w517248

instance w317228 (C : w895502 G H u y) :
    AlgebraicGeometry.Smooth C.w398194 := C.w351380

instance w895013 (C : w895502 G H u y) :
    AlgebraicGeometry.LocallyOfFiniteType C.w398194 :=
  C.w480141

instance w631664 (C : w895502 G H u y) :
    AlgebraicGeometry.QuasiCompact C.w398194 := C.w874195

instance w999465 (C : w895502 G H u y) :
    AlgebraicGeometry.Smooth C.w507278 := C.w048020

instance w596145 (C : w895502 G H u y) :
    AlgebraicGeometry.IsClosedImmersion C.w729444 := C.w824873

theorem w319845 [AlgebraicGeometry.IsAffine V]
    (C : w895502 G H u y) :
    AlgebraicGeometry.IsAffineOpen C.w748910 := by
  show AlgebraicGeometry.IsAffineOpen (H.emb ⁻¹ᵁ H.w210473.basicOpen C.func)
  have h : (H.emb ⁻¹ᵁ H.w210473.basicOpen C.func) = V.basicOpen (H.emb.app ⊤ C.func) :=
    Scheme.preimage_basicOpen H.emb C.func
  rw [h]
  exact (isAffineOpen_top V).basicOpen _

theorem w248179 (C : w895502 G H u y) :
    CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict H.emb (H.w210473.basicOpen C.func))
      C.w748910.ι (H.w210473.basicOpen C.func).ι H.emb :=
  AlgebraicGeometry.isPullback_morphismRestrict H.emb (H.w210473.basicOpen C.func)

end w895502

end w947660

end
