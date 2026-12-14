import Mathlib
import R.M88987
import R.M04054
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

structure w626797 (k : Type u) [Field k] where
  w678970 : Scheme.{u}
  ideal : w678970.IdealSheafData
  boundary : List w678970.IdealSheafData
  w011900 : w678970 ⟶ Spec (CommRingCat.of k)
  center : w678970.IdealSheafData

private theorem w676983 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
  simp

namespace w626797

variable {k : Type u} [Field k]

def v412612 (D : w626797 k) {A : Scheme.{u}} (e : A ≅ D.w678970) : w626797 k where
  w678970 := A
  ideal := D.ideal.comap e.hom
  boundary := D.boundary.map (fun J => J.comap e.hom)
  w011900 := e.hom ≫ D.w011900
  center := D.center.comap e.hom

@[simp]
theorem w096013 (D : w626797 k) {A : Scheme.{u}} (e : A ≅ D.w678970) :
    (D.v412612 e).w678970 = A := rfl

@[simp]
theorem w895622 (D : w626797 k) {A : Scheme.{u}} (e : A ≅ D.w678970) :
    (D.v412612 e).ideal = D.ideal.comap e.hom := rfl

@[simp]
theorem w695766 (D : w626797 k) {A : Scheme.{u}} (e : A ≅ D.w678970) :
    (D.v412612 e).boundary = D.boundary.map (fun J => J.comap e.hom) := rfl

@[simp]
theorem w606141 (D : w626797 k) {A : Scheme.{u}} (e : A ≅ D.w678970) :
    (D.v412612 e).w011900 = e.hom ≫ D.w011900 := rfl

@[simp]
theorem w251100 (D : w626797 k) {A : Scheme.{u}} (e : A ≅ D.w678970) :
    (D.v412612 e).center = D.center.comap e.hom := rfl

private theorem v767143 {K : Type u} [Field K] (A : Scheme.{u})
    (I I' : A.IdealSheafData) (B B' : List A.IdealSheafData)
    (f f' : A ⟶ Spec (CommRingCat.of K)) (C C' : A.IdealSheafData)
    (h1 : I = I') (h2 : B = B') (h3 : f = f') (h4 : C = C') :
    (w626797.mk A I B f C : w626797 K) = w626797.mk A I' B' f' C' := by
  subst h1
  subst h2
  subst h3
  subst h4
  rfl

theorem w406634 (D : w626797 k) : D.v412612 (Iso.refl D.w678970) = D := by
  obtain ⟨A, I, B, f, C⟩ := D
  have h1 : I.comap (𝟙 A) = I := by simp
  have h2 : B.map (fun J => J.comap (𝟙 A)) = B := by simp
  have h3 : 𝟙 A ≫ f = f := Category.id_comp f
  have h4 : C.comap (𝟙 A) = C := by simp
  exact v767143 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

end w626797

def w357905 {k : Type u} [Field k] (P : w626797.{u} k → Prop) : Prop :=
  ∀ (D : w626797.{u} k) (A : Scheme.{u}) (e : A ≅ D.w678970), P D → P (D.v412612 e)

namespace w519411

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def w767405 (s : w519411 p I m E) (i : ℕ) : w626797.{u} k where
  w678970 := s.tow389887.obj i
  ideal := s.ideal i
  boundary := s.boundary i
  w011900 := s.proj i ≫ p
  center := s.tow389887.center i

@[simp]
theorem w822416 (s : w519411 p I m E) (i : ℕ) :
    (s.w767405 i).w678970 = s.tow389887.obj i := rfl

@[simp]
theorem w453721 (s : w519411 p I m E) (i : ℕ) :
    (s.w767405 i).ideal = s.ideal i := rfl

@[simp]
theorem w039286 (s : w519411 p I m E) (i : ℕ) :
    (s.w767405 i).boundary = s.boundary i := rfl

@[simp]
theorem w970090 (s : w519411 p I m E) (i : ℕ) :
    (s.w767405 i).w011900 = s.proj i ≫ p := rfl

@[simp]
theorem w989482 (s : w519411 p I m E) (i : ℕ) :
    (s.w767405 i).center = s.tow389887.center i := rfl

private theorem w737720 {K : Type u} [Field K] {Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of K)} {J : Y.IdealSheafData} {n : ℕ}
    {F : List Y.IdealSheafData} (d : w519411 q J n F) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (h1 : Z = d.tow389887.obj a) (h2 : Z = d.tow389887.obj b) :
    (d.w767405 a).v412612 (eqToIso h1) = (d.w767405 b).v412612 (eqToIso h2) := by
  subst hab
  rfl

variable (s : w519411 p I m E)
  (t : w519411 (s.proj s.tow389887.length ≫ p) (s.ideal s.tow389887.length) m
    (s.boundary s.tow389887.length))

theorem w820172 (hinv : w863653.{u}) {i : ℕ} (h : i < s.tow389887.length) :
    (s.v986445 t hinv).w767405 i =
      (s.w767405 i).v412612 (eqToIso (w570400 s t (le_of_lt h))) := by
  have hle : i ≤ s.tow389887.length := le_of_lt h
  have h1 : s.w569500 t i =
      (s.ideal i).comap (eqToHom (w570400 s t hle)) :=
    w473342 s t hle
  have h2 : s.w331494 t i =
      (s.boundary i).map (fun J => J.comap (eqToHom (w570400 s t hle))) :=
    w383546 s t hle
  have h3 : s.w742456 t i ≫ p =
      eqToHom (w570400 s t hle) ≫ (s.proj i ≫ p) := by
    rw [w058621 s t hle, Category.assoc]
  have h4 : (s.w978381 t).center i =
      (s.tow389887.center i).comap (eqToHom (w570400 s t hle)) :=
    w290759 s t h
  exact w626797.v767143 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem w968271 (hinv : w863653.{u}) :
    (s.v986445 t hinv).w767405 s.tow389887.length =
      ((t.w767405 0).v412612 t.tow389887.isoZero.symm).v412612
        (eqToIso (w570400 s t (le_refl s.tow389887.length))) := by
  have h1 : s.w569500 t s.tow389887.length =
      ((t.ideal 0).comap t.tow389887.isoZero.inv).comap
        (eqToHom (w570400 s t (le_refl s.tow389887.length))) := by
    rw [w473342 s t (le_refl s.tow389887.length), t.w263128, w676983]
  have h2 : s.w331494 t s.tow389887.length =
      ((t.boundary 0).map (fun J => J.comap t.tow389887.isoZero.inv)).map
        (fun J => J.comap (eqToHom (w570400 s t (le_refl s.tow389887.length)))) := by
    rw [w383546 s t (le_refl s.tow389887.length), t.boundary_zero]
    simp only [List.map_map, Function.comp_def, w676983]
  have h3 : s.w742456 t s.tow389887.length ≫ p =
      eqToHom (w570400 s t (le_refl s.tow389887.length)) ≫
        (t.tow389887.isoZero.inv ≫
          (t.proj 0 ≫ (s.proj s.tow389887.length ≫ p))) := by
    rw [w058621 s t (le_refl s.tow389887.length), t.proj_zero]
    simp
  have h4 : (s.w978381 t).center s.tow389887.length =
      ((t.tow389887.center 0).comap t.tow389887.isoZero.inv).comap
        (eqToHom (w570400 s t (le_refl s.tow389887.length))) :=
    w800260 s t
  exact w626797.v767143 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem w585571 (hinv : w863653.{u}) {i : ℕ} (h : s.tow389887.length < i) :
    (s.v986445 t hinv).w767405 i =
      (t.w767405 (i - s.tow389887.length)).v412612
        (eqToIso (w545773 s t h)) := by
  have h1 : s.w569500 t i =
      (t.ideal (i - s.tow389887.length)).comap (eqToHom (w545773 s t h)) :=
    w730339 s t h
  have h2 : s.w331494 t i =
      (t.boundary (i - s.tow389887.length)).map
        (fun J => J.comap (eqToHom (w545773 s t h))) :=
    w244785 s t h
  have h3 : s.w742456 t i ≫ p =
      eqToHom (w545773 s t h) ≫
        (t.proj (i - s.tow389887.length) ≫ (s.proj s.tow389887.length ≫ p)) := by
    rw [w078420 s t h]
    simp only [Category.assoc]
  have h4 : (s.w978381 t).center i =
      (t.tow389887.center (i - s.tow389887.length)).comap
        (eqToHom (w545773 s t h)) :=
    w375188 s t h
  exact w626797.v767143 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem w855491 (hinv : w863653.{u}) (h : 0 < t.tow389887.length) :
    (s.v986445 t hinv).w767405 ((s.v986445 t hinv).tow389887.length) =
      (t.w767405 t.tow389887.length).v412612
        (eqToIso (w359341 s t h)) := by
  have hgt : s.tow389887.length < s.tow389887.length + t.tow389887.length := by omega
  have key : (s.v986445 t hinv).w767405 (s.tow389887.length + t.tow389887.length) =
      (t.w767405 t.tow389887.length).v412612
        (eqToIso (w359341 s t h)) := by
    rw [w585571 s t hinv hgt]
    exact w737720 t (by omega) _ _
  exact key

theorem w096250 (hinv : w863653.{u}) (P : w626797.{u} k → Prop)
    (hP : w357905 P)
    (hs : ∀ i < s.tow389887.length, P (s.w767405 i))
    (ht : ∀ i < t.tow389887.length, P (t.w767405 i))
    (i : ℕ) (hi : i < (s.v986445 t hinv).tow389887.length) :
    P ((s.v986445 t hinv).w767405 i) := by
  have hN : i < s.tow389887.length + t.tow389887.length := hi
  rcases lt_trichotomy i s.tow389887.length with hlt | heq | hgt
  · rw [w820172 s t hinv hlt]
    exact hP (s.w767405 i) _ _ (hs i hlt)
  · subst heq
    rw [w968271 s t hinv]
    exact hP _ _ _ (hP (t.w767405 0) _ _ (ht 0 (by omega)))
  · rw [w585571 s t hinv hgt]
    exact hP (t.w767405 (i - s.tow389887.length)) _ _
      (ht (i - s.tow389887.length) (by omega))

end w519411

end w947660

end
