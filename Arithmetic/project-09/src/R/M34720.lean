import Mathlib
import R.M08729

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

abbrev w297362 (k : Type u) [Field k] (v : Type u) :
    w776099 k v ≅ Spec (CommRingCat.of (MvPolynomial v k)) :=
  AffineSpace.SpecIso v (CommRingCat.of k)

def w576274 (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k →+* Γ(w776099 k v, ⊤) :=
  ((w297362 k v).hom.appTop).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv).hom

def w116157 (k : Type u) [Field k] (v : Type u) :
    Γ(w776099 k v, ⊤) →+* MvPolynomial v k :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom).hom.comp
    ((w297362 k v).inv.appTop).hom

private theorem w017178 {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(Y, ⊤)) :
    e.inv.appTop (e.hom.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id]
  simp

private theorem w544396 {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(X, ⊤)) :
    e.hom.appTop (e.inv.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id]
  simp

private theorem w268419 (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    w576274 k v p =
      (w297362 k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

private theorem w911189 (k : Type u) [Field k] (v : Type u)
    (s : Γ(w776099 k v, ⊤)) :
    w116157 k v s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((w297362 k v).inv.appTop s) := rfl

theorem w075218 (k : Type u) [Field k] (v : Type u) :
    Function.LeftInverse ⇑(w116157 k v) ⇑(w576274 k v) := by
  intro p
  rw [w268419, w911189, w017178]
  simp

theorem w335745 (k : Type u) [Field k] (v : Type u) :
    Function.RightInverse ⇑(w116157 k v) ⇑(w576274 k v) := by
  intro s
  rw [w911189, w268419, Iso.hom_inv_id_apply,
    w544396]

def w748374 (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k ≃+* Γ(w776099 k v, ⊤) where
  toFun := w576274 k v
  invFun := w116157 k v
  left_inv := w075218 k v
  right_inv := w335745 k v
  map_mul' := map_mul (w576274 k v)
  map_add' := map_add (w576274 k v)

theorem w928974 (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    w748374 k v p =
      (w297362 k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

theorem w976511 (k : Type u) [Field k] (v : Type u)
    (s : Γ(w776099 k v, ⊤)) :
    (w748374 k v).symm s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((w297362 k v).inv.appTop s) := rfl

private theorem w880684 (k : Type u) [Field k] (v : Type u) (i : v) :
    (w297362 k v).inv.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.X i) := by
  rw [AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord]

@[simp]
theorem w697926 (k : Type u) [Field k] (v : Type u) (i : v) :
    w748374 k v (MvPolynomial.X i) = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  rw [w928974, ← w880684 k v i, w544396]

@[simp]
theorem w377476 (k : Type u) [Field k] (v : Type u) (i : v) :
    (w748374 k v).symm (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      MvPolynomial.X i := by
  rw [← w697926 k v i, RingEquiv.symm_apply_apply]

theorem w233188 (k : Type u) [Field k] (v : Type u) (c : k) :
    w748374 k v (MvPolynomial.C c) =
      (w643991 k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
  rw [w928974]
  have h2 : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have key : (w297362 k v).inv.appTop
      ((w643991 k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.C c) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp
    rw [← CommRingCat.comp_apply, ← h2, CommRingCat.comp_apply]
    simp
  rw [← key, w544396]

theorem w715650 (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    (w776099 k v).basicOpen (w748374 k v p) =
      (w297362 k v).hom ⁻¹ᵁ
        (Spec (CommRingCat.of (MvPolynomial v k))).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := by
  rw [w928974, Scheme.preimage_basicOpen]
  rfl

theorem w787385 (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    (w776099 k v).basicOpen (w748374 k v p) =
      (w297362 k v).hom ⁻¹ᵁ
        (PrimeSpectrum.basicOpen p : Opens (PrimeSpectrum (MvPolynomial v k))) := by
  rw [w715650, basicOpen_eq_of_affine]

end w947660

end
