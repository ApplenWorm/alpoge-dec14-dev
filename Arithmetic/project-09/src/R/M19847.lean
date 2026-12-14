import Mathlib
import R.M66304
import R.M97060
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

structure w680183 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : Type (u + 1) where
  center : X.IdealSheafData
  w402044 : AlgebraicGeometry.Smooth (center.subschemeι ≫ p)
  w164846 : w537593 p center E
  w589360 : w239683 I center
  obj : Scheme.{u}
  map : obj ⟶ X
  w422292 : w718279 map center
  w225510 : obj.IdealSheafData
  w728797 : w642662 map center * w225510 = I.comap map

namespace w680183

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def w011900 (s : w680183 p I E) : s.obj ⟶ Spec (CommRingCat.of k) := s.map ≫ p

theorem w487666 (s : w680183 p I E) : s.w011900 = s.map ≫ p := rfl

def w504989 (s : w680183 p I E) : s.obj.IdealSheafData :=
  w642662 s.map s.center

theorem w354559 (s : w680183 p I E) : s.w504989 = s.center.comap s.map := rfl

def v064836 (s : w680183 p I E) : List s.obj.IdealSheafData :=
  E.map (w138317 s.map s.center) ++ [s.w504989]

theorem w111417 (s : w680183 p I E) :
    s.v064836 = E.map (w138317 s.map s.center) ++ [s.w504989] := rfl

theorem w810116 (s : w680183 p I E) :
    w669251 s.map s.center I s.w225510 := s.w728797

end w680183

structure w165114 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) extends w129261 X where
  ideal : ∀ i : ℕ, (tow129261.v482225 i).IdealSheafData
  boundary : ∀ i : ℕ, List (tow129261.v482225 i).IdealSheafData
  w263128 : ideal 0 = I.comap (tow129261.w011900 0)
  boundary_zero : boundary 0 = E.map (fun D => D.comap (tow129261.w011900 0))
  w402044 : ∀ i, i < tow129261.length →
    AlgebraicGeometry.Smooth
      ((tow129261.center i).subschemeι ≫ tow129261.w011900 i ≫ p)
  w164846 : ∀ i, i < tow129261.length →
    w537593 (tow129261.w011900 i ≫ p) (tow129261.center i) (boundary i)
  w589360 : ∀ i, i < tow129261.length →
    w239683 (ideal i) (tow129261.center i)
  w723795 : ∀ i, i < tow129261.length →
    w642662 (tow129261.w058096 i) (tow129261.center i) * ideal (i + 1) =
      (ideal i).comap (tow129261.w058096 i)
  w014886 : ∀ i, i < tow129261.length →
    boundary (i + 1) =
      (boundary i).map (w138317 (tow129261.w058096 i) (tow129261.center i)) ++
        [w642662 (tow129261.w058096 i) (tow129261.center i)]

namespace w165114

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def w455660 (s : w165114 p I E) (i : ℕ) :
    s.tow129261.v482225 i ⟶ Spec (CommRingCat.of k) :=
  s.tow129261.w011900 i ≫ p

theorem w883308 (s : w165114 p I E) (i : ℕ) :
    s.w455660 i = s.tow129261.w011900 i ≫ p := rfl

theorem w138301 (s : w165114 p I E) (i : ℕ) (h : i < s.tow129261.length) :
    AlgebraicGeometry.Smooth ((s.tow129261.center i).subschemeι ≫ s.w455660 i) :=
  s.w402044 i h

theorem w862388 (s : w165114 p I E) (i : ℕ) (h : i < s.tow129261.length) :
    w537593 (s.w455660 i) (s.tow129261.center i) (s.boundary i) :=
  s.w164846 i h

def w504989 (s : w165114 p I E) (i : ℕ) : (s.tow129261.v482225 (i + 1)).IdealSheafData :=
  w642662 (s.tow129261.w058096 i) (s.tow129261.center i)

theorem w354559 (s : w165114 p I E) (i : ℕ) :
    s.w504989 i = (s.tow129261.center i).comap (s.tow129261.w058096 i) := rfl

theorem w532375 (s : w165114 p I E) (i : ℕ)
    (h : i < s.tow129261.length) :
    w669251 (s.tow129261.w058096 i) (s.tow129261.center i)
      (s.ideal i) (s.ideal (i + 1)) :=
  s.w723795 i h

theorem w728793 (s : w165114 p I E) (i : ℕ) (h : i < s.tow129261.length) :
    s.boundary (i + 1) =
      (s.boundary i).map
          (w138317 (s.tow129261.w058096 i) (s.tow129261.center i)) ++
        [s.w504989 i] :=
  s.w014886 i h

def w160347 (s : w165114 p I E) :
    (s.tow129261.v482225 s.tow129261.length).IdealSheafData :=
  s.ideal s.tow129261.length

theorem w433139 (s : w165114 p I E) :
    s.w160347 = s.ideal s.tow129261.length := rfl

def w894345 (s : w165114 p I E) :
    List (s.tow129261.v482225 s.tow129261.length).IdealSheafData :=
  s.boundary s.tow129261.length

theorem w752846 (s : w165114 p I E) :
    s.w894345 = s.boundary s.tow129261.length := rfl

def w814892 (s : w165114 p I E) : Prop := s.w160347 = ⊤

theorem w643998 (s : w165114 p I E) : s.w814892 ↔ s.w160347 = ⊤ := Iff.rfl

end w165114

end w947660
