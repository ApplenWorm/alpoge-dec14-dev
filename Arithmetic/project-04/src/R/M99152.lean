import Mathlib
import R.M98547
import R.M66304
import R.M97060
import R.M29553
import R.M19847
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w829270 : WithBot ℕ∞ → ℕ
  | ⊥ => 0
  | (n : ℕ∞) => n.toNat + 1

theorem w496210 : w829270 ⊥ = 0 := rfl

theorem w472781 (n : ℕ∞) : w829270 (n : WithBot ℕ∞) = n.toNat + 1 := rfl

def w217395 (X : Scheme.{u}) : ℕ := w829270 (topologicalKrullDim ↥X)

theorem w778006 (X : Scheme.{u}) : w217395 X = w829270 (topologicalKrullDim ↥X) := rfl

theorem w031726 (X Y : Scheme.{u})
    (h : topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y)
    (hY : topologicalKrullDim ↥Y < ⊤) :
    w217395 X ≤ w217395 Y := by
  rcases eq_or_ne (topologicalKrullDim ↥X) ⊥ with hX | hX
  · simp [w778006, hX, w496210]
  · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hX
    have w569949 : topologicalKrullDim ↥Y ≠ ⊥ := by
      intro w055743
      rw [w055743, le_bot_iff] at h
      exact hX h
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp w569949
    have hab : a ≤ b := by
      rw [← ha, ← hb] at h
      exact_mod_cast h
    have w474032 : b ≠ ⊤ := by
      intro hbt
      rw [← hb, hbt] at hY
      exact lt_irrefl _ hY
    have w912980 : a ≠ ⊤ := by
      intro hat
      rw [hat, top_le_iff] at hab
      exact w474032 hab
    have hle : a.toNat ≤ b.toNat := by
      lift a to ℕ using w912980
      lift b to ℕ using w474032
      simpa using hab
    rw [w778006 X, w778006 Y, ← ha, ← hb, w472781, w472781]
    omega

structure w933046 : Type (u + 1) where
  base : Type u
  [instField : Field base]
  scheme : Scheme.{u}
  w011900 : scheme ⟶ Spec (CommRingCat.of base)
  ideal : scheme.IdealSheafData
  mult : ℕ
  boundary : List scheme.IdealSheafData

attribute [instance] w933046.instField

theorem w933046.v116813 {k : Type u} [w238239 : Field k] (X : Scheme.{u}) (m : ℕ)
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData}
    {E E' : List X.IdealSheafData} (hp : p = p') (hI : I = I') (hE : E = E') :
    @w933046.mk k w238239 X p I m E = @w933046.mk k w238239 X p' I' m E' := by
  subst hp
  subst hI
  subst hE
  rfl

abbrev w933046.dim (T : w933046.{u}) : ℕ := w217395 T.scheme

theorem w933046.v896824 (T : w933046.{u}) : T.dim = w217395 T.scheme := rfl

structure w933046.v225906 (T : w933046.{u}) : Prop where
  charZero : CharZero T.base
  w921582 : AlgebraicGeometry.LocallyOfFiniteType T.w011900
  w388907 : w378854 T.ideal
  one_le_mult : 1 ≤ T.mult
  w004176 : AlgebraicGeometry.QuasiCompact T.w011900
  smooth : AlgebraicGeometry.Smooth T.w011900
  w240350 : w059955 T.w011900 T.boundary

theorem w933046.v225906.w718386 {T : w933046.{u}} (h : T.v225906) :
    CharZero T.base := h.charZero

theorem w933046.v225906.w324902 {T : w933046.{u}} (h : T.v225906) :
    AlgebraicGeometry.Smooth T.w011900 := h.smooth

theorem w933046.v225906.w094521 {T : w933046.{u}} (h : T.v225906) :
    AlgebraicGeometry.LocallyOfFiniteType T.w011900 := h.w921582

theorem w933046.v225906.w705654 {T : w933046.{u}} (h : T.v225906) :
    AlgebraicGeometry.QuasiCompact T.w011900 := h.w004176

theorem w933046.v225906.w156816 {T : w933046.{u}} (h : T.v225906) :
    w378854 T.ideal := h.w388907

theorem w933046.v225906.w047903 {T : w933046.{u}} (h : T.v225906) :
    w059955 T.w011900 T.boundary := h.w240350

theorem w933046.v225906.w649554 {T : w933046.{u}} (h : T.v225906) :
    1 ≤ T.mult := h.one_le_mult

structure w570236 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends w129261 X where
  ideal : ∀ i : ℕ, (tow129261.v482225 i).IdealSheafData
  boundary : ∀ i : ℕ, List (tow129261.v482225 i).IdealSheafData
  w263128 : ideal 0 = I.comap tow129261.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap tow129261.isoZero.hom)
  w402044 : ∀ i, i < tow129261.length →
    AlgebraicGeometry.Smooth
      ((tow129261.center i).subschemeι ≫ tow129261.w011900 i ≫ p)
  w164846 : ∀ i, i < tow129261.length →
    w537593 (tow129261.w011900 i ≫ p) (tow129261.center i) (boundary i)
  w425098 : ∀ i, i < tow129261.length →
    ((tow129261.center i).support : Set ↥(tow129261.v482225 i)) ⊆ w185976 (ideal i) m
  w723795 : ∀ i, i < tow129261.length →
    w642662 (tow129261.w058096 i) (tow129261.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (tow129261.w058096 i)
  w014886 : ∀ i, i < tow129261.length →
    boundary (i + 1) =
      (boundary i).map (w138317 (tow129261.w058096 i) (tow129261.center i)) ++
        [w642662 (tow129261.w058096 i) (tow129261.center i)]

namespace w570236

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def w468724 (s : w570236 p I m E) (i : ℕ) :
    s.tow129261.v482225 i ⟶ Spec (CommRingCat.of k) :=
  s.tow129261.w011900 i ≫ p

theorem w636240 (s : w570236 p I m E) (i : ℕ) :
    s.w468724 i = s.tow129261.w011900 i ≫ p := rfl

def w504989 (s : w570236 p I m E) (i : ℕ) :
    (s.tow129261.v482225 (i + 1)).IdealSheafData :=
  w642662 (s.tow129261.w058096 i) (s.tow129261.center i)

theorem w354559 (s : w570236 p I m E) (i : ℕ) :
    s.w504989 i = (s.tow129261.center i).comap (s.tow129261.w058096 i) := rfl

def w160347 (s : w570236 p I m E) :
    (s.tow129261.v482225 s.tow129261.length).IdealSheafData :=
  s.ideal s.tow129261.length

theorem w433139 (s : w570236 p I m E) :
    s.w160347 = s.ideal s.tow129261.length := rfl

def w894345 (s : w570236 p I m E) :
    List (s.tow129261.v482225 s.tow129261.length).IdealSheafData :=
  s.boundary s.tow129261.length

theorem w752846 (s : w570236 p I m E) :
    s.w894345 = s.boundary s.tow129261.length := rfl

def w814892 (s : w570236 p I m E) : Prop :=
  w185976 s.w160347 m = ∅

theorem w643998 (s : w570236 p I m E) :
    s.w814892 ↔ w185976 s.w160347 m = ∅ := Iff.rfl

end w570236

def w244218 (X : Scheme.{u}) : w129261 X where
  length := 0
  w719260 := (CategoryTheory.Functor.const ℕᵒᵖ).obj X
  isoZero := Iso.refl X
  center := fun _ => ⊥
  w422292 := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem w130273 (X : Scheme.{u}) : (w244218 X).length = 0 := rfl

def w035775 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : w570236 p I m E where
  tow129261 := w244218 X
  ideal := fun _ => I.comap (w244218 X).isoZero.hom
  boundary := fun _ => E.map (fun D => D.comap (w244218 X).isoZero.hom)
  w263128 := rfl
  boundary_zero := rfl
  w402044 := fun i hi => absurd hi (Nat.not_lt_zero i)
  w164846 := fun i hi => absurd hi (Nat.not_lt_zero i)
  w425098 := fun i hi => absurd hi (Nat.not_lt_zero i)
  w723795 := fun i hi => absurd hi (Nat.not_lt_zero i)
  w014886 := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem w201630 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (w035775 p I m E).tow129261.length = 0 := rfl

abbrev w933046.v623521 (T : w933046.{u}) : Type (u + 1) :=
  w570236 T.w011900 T.ideal T.mult T.boundary

def w015599 : Type (u + 1) := ∀ T : w933046.{u}, T.v623521

theorem w015599.w631708 (L : w015599.{u})
    {T T' : w933046.{u}} (h : T = T') :
    HEq (L T).tow129261 (L T').tow129261 := by
  subst h; rfl

def w608844 : w015599.{u} :=
  fun (T : w933046.{u}) => w035775 T.w011900 T.ideal T.mult T.boundary

structure w534677 : Type (u + 1) where
  w899051 : w015599.{u}
  w196899 : w015599.{u}

def w296028 : w534677.{u} where
  w899051 := w608844
  w196899 := w608844

section w913166

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def w076838 (s : w570236 p I m E) : Prop :=
  ∀ i, i < s.tow129261.length → ∀ J : (s.tow129261.v482225 i).IdealSheafData,
    ((s.tow129261.center i).support : Set ↥(s.tow129261.v482225 i)) ⊆
        (J.support : Set ↥(s.tow129261.v482225 i)) →
      J ≤ s.tow129261.center i

theorem w742701 (s : w570236 p I m E) :
    s.ideal 0 = I.comap (s.tow129261.w011900 0) := by
  rw [s.w263128, s.tow129261.w019596]

theorem w007590 (s : w570236 p I m E) :
    s.boundary 0 = E.map (fun D => D.comap (s.tow129261.w011900 0)) := by
  rw [s.boundary_zero, s.tow129261.w019596]

theorem w887700 (s : w570236 p I 1 E) (i : ℕ)
    (h : i < s.tow129261.length) :
    w642662 (s.tow129261.w058096 i) (s.tow129261.center i) * s.ideal (i + 1) =
      (s.ideal i).comap (s.tow129261.w058096 i) := by
  have hs := s.w723795 i h
  rwa [pow_one] at hs

theorem w400753 (s : w570236 p I 1 E)
    (hmax : w076838 s) (i : ℕ) (h : i < s.tow129261.length) :
    w239683 (s.ideal i) (s.tow129261.center i) := by
  rw [w298017]
  refine hmax i h (s.ideal i) ?_
  intro x hx
  have hx' := s.w425098 i h hx
  rw [w344998] at hx'
  exact hx'

def w570236.w134221 (s : w570236 p I 1 E) (hmax : w076838 s) :
    w165114 p I E where
  tow129261 := s.tow129261
  ideal := s.ideal
  boundary := s.boundary
  w263128 := w742701 s
  boundary_zero := w007590 s
  w402044 := s.w402044
  w164846 := s.w164846
  w589360 := fun i h => w400753 s hmax i h
  w723795 := fun i h => w887700 s i h
  w014886 := s.w014886

@[simp]
theorem w570236.w083339 (s : w570236 p I 1 E)
    (hmax : w076838 s) :
    (s.w134221 hmax).tow129261 = s.tow129261 := rfl

@[simp]
theorem w570236.w709319 (s : w570236 p I 1 E)
    (hmax : w076838 s) :
    (s.w134221 hmax).w160347 = s.w160347 := rfl

end w913166

end w947660
