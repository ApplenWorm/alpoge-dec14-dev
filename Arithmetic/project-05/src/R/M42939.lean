import Mathlib
import R.M66304
import R.M97060
import R.M29553
import R.M91027
import R.M37445
import R.M19847
import R.M99152
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w933046

def w375917 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) : w933046.{u} where
  base := k'
  instField := inferInstance
  scheme := Y
  w011900 := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map fun D => D.comap h

theorem w272481 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.w375917 Y k' q h).base = k' := rfl

@[simp] theorem w022071 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.w375917 Y k' q h).scheme = Y := rfl

theorem w783405 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.w375917 Y k' q h).w011900 = q := rfl

@[simp] theorem w230240 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.w375917 Y k' q h).ideal = T.ideal.comap h := rfl

@[simp] theorem w170265 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.w375917 Y k' q h).mult = T.mult := rfl

@[simp] theorem w170835 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.w375917 Y k' q h).boundary = T.boundary.map fun D => D.comap h := rfl

theorem w853041 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    T.w375917 Y T.base q h = T.w140027 Y q h :=
  rfl

theorem w277430 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.w375917 Y k' q h).boundary.length = T.boundary.length :=
  List.length_map _

theorem w062295 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.w140027 Y q h).boundary.length = T.boundary.length :=
  (congrArg List.length (w933046.w970315 T Y q h)).trans (List.length_map _)

end w933046

def w093709 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.w375917 Y k' q h).boundary.length :=
  Fin.cast (w933046.w277430 T Y k' q h).symm

theorem w453971 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((w093709 T Y k' q h j : Fin (T.w375917 Y k' q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def w980134 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.w140027 Y q h).boundary.length :=
  Fin.cast (w933046.w062295 T Y q h).symm

theorem w930657 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((w980134 T Y q h j : Fin (T.w140027 Y q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def w127129 {Y : Scheme.{u}} (C S : Set ↥Y) : Prop :=
  IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C

theorem w050688 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ v932612 L J ↔ w127129 C ↑(w265349 L J).support :=
  Iff.rfl

abbrev w442340 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : List X'.IdealSheafData :=
  L.map (w138317 π Z) ++ [w642662 π Z]

theorem w011648 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    (w442340 π Z L).length = L.length + 1 := by
  simp [w442340]

def w141035 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    Fin (w442340 π Z L).length :=
  Fin.cast (w011648 π Z L).symm j.castSucc

theorem w293569 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    ((w141035 π Z L j : Fin (w442340 π Z L).length) : ℕ) = (j : ℕ) := rfl

def w690447 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Fin (w442340 π Z L).length :=
  Fin.cast (w011648 π Z L).symm (Fin.last L.length)

theorem w533821 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    ((w690447 π Z L : Fin (w442340 π Z L).length) : ℕ) = L.length := rfl

def w102035 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (w442340 π Z L).length)) : Finset (Fin L.length) :=
  Finset.univ.filter fun j => w141035 π Z L j ∈ J'

theorem w055642 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (w442340 π Z L).length)) (j : Fin L.length) :
    j ∈ w102035 π Z L J' ↔ w141035 π Z L j ∈ J' := by
  simp [w102035]

def w278868 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (w825371 : IsOpen (⇑(w265349 L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (w265349 L J).subscheme.Opens :=
  ⟨⇑(w265349 L J).subschemeι ⁻¹' ⋃₀ 𝒞, w825371⟩

def w890471 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (w825371 : IsOpen (⇑(w265349 L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    Y.IdealSheafData :=
  Scheme.Hom.ker ((w278868 L J 𝒞 w825371).ι ≫ (w265349 L J).subschemeι)

theorem w789876 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (w825371 : IsOpen (⇑(w265349 L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    w890471 L J 𝒞 w825371 =
      Scheme.Hom.ker ((w278868 L J 𝒞 w825371).ι ≫ (w265349 L J).subschemeι) := rfl

structure w565862 : Prop where
  w406406 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ J : Finset (Fin T.boundary.length),
      (v932612 T.boundary J).Nonempty → J.card < w217395 T.scheme
  w274248 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.w375917 Y k' q g).v225906 →
      ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
        𝒞 ⊆ v932612 T.boundary J →
        ∀ w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
          ∃ w704327 : IsOpen (⇑(w265349 (T.w375917 Y k' q g).boundary
                  (J.image (w093709 T Y k' q g))).subschemeι ⁻¹'
                ⋃₀ {C' : Set ↥Y | C' ∈ v932612 (T.w375917 Y k' q g).boundary
                    (J.image (w093709 T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
            (w890471 T.boundary J 𝒞 w825371).comap g =
              w890471 (T.w375917 Y k' q g).boundary
                (J.image (w093709 T Y k' q g))
                {C' : Set ↥Y | C' ∈ v932612 (T.w375917 Y k' q g).boundary
                    (J.image (w093709 T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} w704327
  w402044 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ v932612 T.boundary J →
      ∀ w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        AlgebraicGeometry.Smooth ((w890471 T.boundary J 𝒞 w825371).subschemeι ≫ T.w011900)
  w164846 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ v932612 T.boundary J →
      ∀ w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        w537593 T.w011900 (w890471 T.boundary J 𝒞 w825371) T.boundary
  w321578 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ v932612 T.boundary J →
      ∀ w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        (↑(w890471 T.boundary J 𝒞 w825371).support : Set ↥T.scheme) = ⋃₀ 𝒞
  w563350 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900) →
      w537593 T.w011900 Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), w718279 π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (w138317 π Z D).comap U'.ι * ((w642662 π Z).comap U'.ι) ^ ε
  w836994 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.w375917 Y k' q g).v225906 →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ v932612 (T.w375917 Y k' q g).boundary
            (J.image (w093709 T Y k' q g)) →
        ∃ C ∈ v932612 T.boundary J,
          Set.MapsTo (⇑g) C' C ∧
            ∀ (w005195 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint w005195 C' → IsGenericPoint ξ C → g w005195 = ξ
  w879052 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.w375917 Y k' q g).v225906 →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ v932612 T.boundary J →
        ∀ y : ↥Y, g y ∈ C →
          ∃ C' ∈ v932612 (T.w375917 Y k' q g).boundary
              (J.image (w093709 T Y k' q g)),
            y ∈ C' ∧
              ∀ (w005195 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint w005195 C' → IsGenericPoint ξ C → g w005195 = ξ
  w383950 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.w011900 = q →
      (T.w140027 Y q h).v225906 →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ v932612 (T.w140027 Y q h).boundary
            (J.image (w980134 T Y q h)) →
        ∃ C ∈ v932612 T.boundary J,
          Set.MapsTo (⇑h) C' C ∧
            ∀ (w005195 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint w005195 C' → IsGenericPoint ξ C → h w005195 = ξ
  w357191 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.w011900 = q →
      (T.w140027 Y q h).v225906 →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ v932612 T.boundary J →
        ∀ y : ↥Y, h y ∈ C →
          ∃ C' ∈ v932612 (T.w140027 Y q h).boundary
              (J.image (w980134 T Y q h)),
            y ∈ C' ∧
              ∀ (w005195 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint w005195 C' → IsGenericPoint ξ C → h w005195 = ξ
  w128384 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ J : Finset (Fin T.boundary.length),
      ∀ C ∈ v932612 T.boundary J, ∀ C' ∈ v932612 T.boundary J, C ≠ C' → Disjoint C C'
  w267414 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ J : Finset (Fin T.boundary.length), (v932612 T.boundary J).Finite
  w285878 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ v932612 T.boundary J →
      ∀ i : Fin T.boundary.length,
        (C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J)
  w481819 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (J₀ : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ v932612 T.boundary J₀ →
      ∀ w825371 : IsOpen (⇑(w265349 T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
        w718279 π (w890471 T.boundary J₀ 𝒞 w825371) →
        ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥X'),
          C' ∈ v932612
              (w442340 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary)
              (J.image (w141035 π (w890471 T.boundary J₀ 𝒞 w825371) T.boundary)) →
          ∀ w005195 : ↥X', IsGenericPoint w005195 C' →
            w005195 ∉ (w642662 π (w890471 T.boundary J₀ 𝒞 w825371)).support ∧
              ∃ C ∈ v932612 T.boundary J, C ∉ 𝒞 ∧
                C' = closure ((⇑π ⁻¹' C) \
                    (↑(w642662 π (w890471 T.boundary J₀ 𝒞 w825371)).support :
                      Set ↥X')) ∧
                  ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π w005195 = ξ
  w031506 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (s : T.v623521) (i : ℕ), i ≤ s.tow129261.length →
      w217395 (s.tow129261.v482225 i) ≤ T.dim
  w906362 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((w265349 T.boundary J).subschemeι ≫ T.w011900)
  w857543 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (s : T.v623521) (i : ℕ), i ≤ s.tow129261.length → (T.v538031 s i).v225906
  w798392 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ I : T.scheme.IdealSheafData, w378854 I →
      ∃ B : ℕ, ∀ x : ↥T.scheme, w900427 I x ≤ (B : ℕ∞)
  w696851 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), w718279 π Z →
      ∀ x' : ↥X', x' ∉ (w642662 π Z).support →
        ∀ A : T.scheme.IdealSheafData, w900427 (A.comap π) x' = w900427 A (π x')
  w744815 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → w900427 D x = 1
  w262428 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ v932612 T.boundary J →
      IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)
  w719421 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ E' : List T.scheme.IdealSheafData, w933046.w189128 T.boundary E' →
      (T.w430183 E').v225906

end w947660

end
