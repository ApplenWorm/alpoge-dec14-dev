import Mathlib
import R.M09175
import R.M25534
import R.M29553
import R.M91027
import R.M37445
import R.M24460
import R.M42939
import R.M20838
import R.M65158
import R.M63390
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w067216

theorem w259969 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    (T.w375917 Y k' q g).boundary.length = T.boundary.length :=
  w933046.w277430 T Y k' q g

def w449067 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.w375917 Y k' q g).boundary.length :=
  w093709 T Y k' q g

@[simp]
theorem w369894 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((w449067 T Y k' q g j : Fin (T.w375917 Y k' q g).boundary.length) : ℕ) = (j : ℕ) :=
  w453971 T Y k' q g j

def w829517 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin (T.w375917 Y k' q g).boundary.length → Fin T.boundary.length :=
  Fin.cast (w933046.w277430 T Y k' q g)

@[simp]
theorem w121134 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.w375917 Y k' q g).boundary.length) :
    ((w829517 T Y k' q g j : Fin T.boundary.length) : ℕ) = (j : ℕ) :=
  rfl

@[simp]
theorem w543050 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    w829517 T Y k' q g (w449067 T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [w121134, w369894]

@[simp]
theorem w151969 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.w375917 Y k' q g).boundary.length) :
    w449067 T Y k' q g (w829517 T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [w369894, w121134]

def w577281 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.w140027 Y q g).boundary.length :=
  w980134 T Y q g

@[simp]
theorem w776260 (T : w933046.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((w577281 T Y q g j : Fin (T.w140027 Y q g).boundary.length) : ℕ) = (j : ℕ) :=
  w930657 T Y q g j

theorem w604849 (T : w933046.{u})
    (hT : w006461 T) (x : ↥T.scheme) (hx : x ∈ w185976 T.ideal T.mult) :
    ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i : Fin T.boundary.length =>
          (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ := by
  obtain ⟨U, hxU, a, w295639⟩ := hT.w901108 x hx
  exact ⟨U, hxU, a, w295639⟩

theorem w519340 (T : w933046.{u}) (hV : T.v225906)
    (h : ∀ x ∈ w185976 T.ideal T.mult,
      ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
        T.ideal.comap U.ι =
          (List.ofFn fun i : Fin T.boundary.length =>
            (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    w006461 T := by
  refine ⟨hV, ?_⟩
  intro x hx
  obtain ⟨U, hxU, a, w295639⟩ := h x hx
  exact ⟨U, hxU, a, w295639⟩

def w292483 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop :=
  ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ v932612 T.boundary J →
    ∀ w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ w704327 : IsOpen (⇑(w265349 (T.w375917 Y k' q g).boundary
          (Finset.image (w449067 T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ v932612 (T.w375917 Y k' q g).boundary
              (Finset.image (w449067 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (w890471 T.boundary J 𝒞 w825371).comap g =
          w890471 (T.w375917 Y k' q g).boundary
            (Finset.image (w449067 T Y k' q g) J)
            {C' | C' ∈ v932612 (T.w375917 Y k' q g).boundary
              (Finset.image (w449067 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} w704327

structure w640592 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop where
  w879711 : ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ v932612 T.boundary J →
    ∀ w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ w704327 : IsOpen (⇑(w265349 (T.w375917 Y k' q g).boundary
          (Finset.image (w449067 T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ v932612 (T.w375917 Y k' q g).boundary
              (Finset.image (w449067 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (w890471 T.boundary J 𝒞 w825371).comap g =
          w890471 (T.w375917 Y k' q g).boundary
            (Finset.image (w449067 T Y k' q g) J)
            {C' | C' ∈ v932612 (T.w375917 Y k' q g).boundary
              (Finset.image (w449067 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} w704327
  w718467 : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C' ∈ v932612 (T.w375917 Y k' q g).boundary (Finset.image (w449067 T Y k' q g) J),
      ∃ C ∈ v932612 T.boundary J, Set.MapsTo (⇑g) C' C ∧
        ∀ (w005195 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint w005195 C' → IsGenericPoint ξ C → g w005195 = ξ
  w228652 : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C ∈ v932612 T.boundary J, ∀ y : ↥Y, g y ∈ C →
      ∃ C' ∈ v932612 (T.w375917 Y k' q g).boundary (Finset.image (w449067 T Y k' q g) J),
        y ∈ C' ∧
          ∀ (w005195 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint w005195 C' → IsGenericPoint ξ C → g w005195 = ξ
  w976147 : ∀ (I : T.scheme.IdealSheafData) (y : ↥Y), w900427 (I.comap g) y = w900427 I (g y)

theorem w640592.w741857 {T : w933046.{u}} {Y : Scheme.{u}}
    {k' : Type u} [Field k'] {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme}
    (hP : w640592 T Y k' q g) : w292483 T Y k' q g :=
  hP.w879711

theorem w142768 {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (I' : Y'.IdealSheafData) (m' : ℕ) (L' : List Y'.IdealSheafData) :
    (v233583 I m L).Le (v233583 I' m' L') ↔
      ((v233583 I m L).v574918 (v233583 I' m' L') ∨
        (w814858 I m L = w814858 I' m' L' ∧ w265872 I m L = w265872 I' m' L' ∧
          w797292 (w488380 I m L) = w797292 (w488380 I' m' L'))) :=
  Iff.rfl

theorem w013110 (w944651 : w565862.{u}) (T : w933046.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (_hT : w006461 T)
    (w145549 : w006461 (T.w375917 Y k' q g))
    (hP : w640592 T Y k' q g)
    (h0 : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary ≠ 0) :
    w814858 T.ideal T.mult T.boundary ≠ 0 ∧
      w814858 T.ideal T.mult T.boundary ≤
        w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
          (T.w375917 Y k' q g).boundary := by
  obtain ⟨J', C', w439582, w455385, w955860⟩ :=
    w786215 (T.w375917 Y k' q g).ideal
      (T.w375917 Y k' q g).mult (T.w375917 Y k' q g).boundary h0
  have hinj : Function.Injective (w829517 T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg (fun z : Fin T.boundary.length => (z : ℕ)) hab
    simpa using h
  have w513829 : Finset.image (w449067 T Y k' q g)
      (Finset.image (w829517 T Y k' q g) J') = J' := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rwa [w151969]
    · intro hx
      exact Finset.mem_image.2 ⟨w829517 T Y k' q g x,
        Finset.mem_image.2 ⟨x, hx, rfl⟩, w151969 T Y k' q g x⟩
  obtain ⟨C, hC, -, hgen⟩ :=
    hP.w718467 (Finset.image (w829517 T Y k' q g) J') C'
      (by rw [w513829]; exact w455385)
  have h4 : g (w740098 w455385).genericPoint
      = (w740098 hC).genericPoint :=
    hgen _ _ (w317474 w455385)
      (w317474 hC)
  have heq : w477513 (T.w375917 Y k' q g).ideal C' = w477513 T.ideal C := by
    have e1 : w477513 (T.w375917 Y k' q g).ideal C'
        = w900427 (T.w375917 Y k' q g).ideal
            (w740098 w455385).genericPoint :=
      w828090 _ w455385
    have e2 : w900427 (T.w375917 Y k' q g).ideal
          (w740098 w455385).genericPoint
        = w900427 T.ideal (g (w740098 w455385).genericPoint) :=
      hP.w976147 T.ideal _
    have w694113 : w477513 T.ideal C
        = w900427 T.ideal (w740098 hC).genericPoint :=
      w828090 _ hC
    rw [e1, e2, h4, w694113]
  have w367925 : (T.mult : ℕ∞) ≤ w477513 T.ideal C := by
    have hx : (T.mult : ℕ∞) ≤ w477513 (T.w375917 Y k' q g).ideal C' := w955860
    rw [heq] at hx
    exact hx
  have w332771 : (Finset.image (w829517 T Y k' q g) J').card = J'.card :=
    Finset.card_image_of_injective J' hinj
  have w000358 : w549788 T.ideal T.mult T.boundary
      (w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary)
      (Finset.image (w829517 T Y k' q g) J') C :=
    ⟨w332771.trans w439582, hC, w367925⟩
  have w313712 : 1 ≤ w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
      (T.w375917 Y k' q g).boundary := Nat.pos_of_ne_zero h0
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      w549788 T.ideal T.mult T.boundary r J C :=
    ⟨w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary, w313712,
      Finset.image (w829517 T Y k' q g) J', C, w000358⟩
  have hspec := w539173 T.ideal T.mult T.boundary hex
  refine ⟨?_, hspec.2.2 _ w313712 _ _ w000358⟩
  have h1 := hspec.1
  omega

theorem w121728 (w012606 : w565862.{u}) (T : w933046.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : w006461 T)
    (hT' : w006461 (T.w375917 Y k' q g))
    (hP : w640592 T Y k' q g)
    (w159613 : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary = w814858 T.ideal T.mult T.boundary)
    (h0 : w814858 T.ideal T.mult T.boundary ≠ 0) :
    w265872 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary ≤ w265872 T.ideal T.mult T.boundary := by
  have w918091 : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
      (T.w375917 Y k' q g).boundary ≠ 0 := by
    rw [w159613]
    exact h0
  obtain ⟨J', C', w239094, w955860⟩ := (w259122 w012606 hT' w918091).1
  have w490707 :
      J'.card = w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
          (T.w375917 Y k' q g).boundary ∧
        C' ∈ v932612 (T.w375917 Y k' q g).boundary J' ∧
        ((T.w375917 Y k' q g).mult : ℕ∞) ≤
          w477513 (T.w375917 Y k' q g).ideal C' := w239094
  obtain ⟨w439582, w319398, w308635⟩ := w490707
  have w489855 : Function.Injective (w829517 T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg Fin.val hab
    rwa [w121134, w121134] at h
  have w102701 : Finset.image (w449067 T Y k' q g)
      (Finset.image (w829517 T Y k' q g) J') = J' := by
    apply Finset.ext
    intro j
    constructor
    · intro hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rw [w151969]
      exact hb
    · intro hj
      exact Finset.mem_image.2 ⟨w829517 T Y k' q g j,
        Finset.mem_image.2 ⟨j, hj, rfl⟩, w151969 T Y k' q g j⟩
  have hmem : C' ∈ v932612 (T.w375917 Y k' q g).boundary
      (Finset.image (w449067 T Y k' q g) (Finset.image (w829517 T Y k' q g) J')) := by
    rw [w102701]
    exact w319398
  obtain ⟨C, hC, w502386, hgen⟩ :=
    hP.w718467 (Finset.image (w829517 T Y k' q g) J') C' hmem
  have hg : g (w740098 w319398).genericPoint =
      (w740098 hC).genericPoint :=
    hgen _ _ (w317474 w319398)
      (w317474 hC)
  have w472461 : w477513 (T.w375917 Y k' q g).ideal C' = w477513 T.ideal C := by
    rw [w828090 (T.w375917 Y k' q g).ideal w319398,
      w828090 T.ideal hC, ← hg]
    exact hP.w976147 T.ideal (w740098 w319398).genericPoint
  have w332771 : (Finset.image (w829517 T Y k' q g) J').card
      = w814858 T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ w489855, w439582]
    exact w159613
  have w518732 : (T.mult : ℕ∞) ≤ w477513 T.ideal C := by
    have hb := w308635
    rw [w472461] at hb
    exact hb
  have w276348 : w549788 T.ideal T.mult T.boundary (w814858 T.ideal T.mult T.boundary)
      (Finset.image (w829517 T Y k' q g) J') C :=
    And.intro w332771 (And.intro hC w518732)
  have w471838 := (w259122 w012606 hT h0).2.1 _ _ w276348
  rw [← w955860, w472461]
  exact w471838

private theorem w896393 {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (I' : Y'.IdealSheafData) (m' : ℕ)
    (L' : List Y'.IdealSheafData) :
    (v233583 I m L).v574918 (v233583 I' m' L') ↔
      (w814858 I m L < w814858 I' m' L' ∨
        (w814858 I m L = w814858 I' m' L' ∧
          (w265872 I' m' L' < w265872 I m L ∨
            (w265872 I m L = w265872 I' m' L' ∧
              List.Lex (· < ·) (w797292 (w488380 I m L))
                (w797292 (w488380 I' m' L')))))) :=
  Iff.rfl

private theorem w982471 (T : w933046.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Function.Injective (w829517 T Y k' q g) := by
  intro a b h
  apply Fin.val_injective
  rw [← w121134 T Y k' q g a, ← w121134 T Y k' q g b, h]

private theorem w527178 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    StrictMono (w449067 T Y k' q g) := by
  intro a b hab
  have h : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hab
  rw [Fin.lt_def, w369894, w369894]
  exact h

private theorem w370693 (T : w933046.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    w797292 (Finset.image (w449067 T Y k' q g) J) = w797292 J := by
  rw [w422099 (w449067 T Y k' q g)
    (w527178 T Y k' q g) J]
  simp only [w369894]
  rfl

private theorem w510204 (T : w933046.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (hP : w640592 T Y k' q g) (J : Finset (Fin T.boundary.length))
    (C' : Set ↥Y) (C : Set ↥T.scheme)
    (hC' : C' ∈ v932612 (T.w375917 Y k' q g).boundary
      (Finset.image (w449067 T Y k' q g) J))
    (hC : C ∈ v932612 T.boundary J)
    (hgen : ∀ (w005195 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint w005195 C' → IsGenericPoint ξ C → g w005195 = ξ) :
    w477513 (T.w375917 Y k' q g).ideal C' = w477513 T.ideal C := by
  have h1 := w828090 (T.w375917 Y k' q g).ideal hC'
  have h2 := w828090 T.ideal hC
  have hg := hgen (w740098 hC').genericPoint
      (w740098 hC).genericPoint
      (w317474 hC')
      (w317474 hC)
  have h3 := hP.w976147 T.ideal (w740098 hC').genericPoint
  exact h1.trans (h3.trans ((congrArg (w900427 T.ideal) hg).trans h2.symm))

theorem w923190 (w012606 : w565862.{u}) (T : w933046.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : w006461 T)
    (hT' : w006461 (T.w375917 Y k' q g))
    (hP : w640592 T Y k' q g) :
    w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary = 0 ∨
      (v233583 T.ideal T.mult T.boundary).Le
        (v233583 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
          (T.w375917 Y k' q g).boundary) := by
  by_cases w918091 : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
      (T.w375917 Y k' q g).boundary = 0
  · exact Or.inl w918091
  refine Or.inr ?_
  obtain ⟨h0, hle⟩ := w013110 w012606 T Y k' q g hT hT' hP w918091
  rw [w142768, w896393]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (Or.inl hlt)
  have w773673 := w121728 w012606 T Y k' q g hT hT' hP heq.symm h0
  rcases lt_or_eq_of_le w773673 with w930122 | w835561
  · exact Or.inl (Or.inr ⟨heq, Or.inl w930122⟩)
  have w835895 := w590766 w012606 hT h0
  have w270845 := w590766 w012606 hT' w918091
  have w731227 : ∃ C : Set ↥Y,
      w549788 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary
        (w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
          (T.w375917 Y k' q g).boundary)
        (w488380 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
          (T.w375917 Y k' q g).boundary) C ∧
        w477513 (T.w375917 Y k' q g).ideal C =
          w265872 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
            (T.w375917 Y k' q g).boundary := And.left w270845
  obtain ⟨C', w239094, w949029⟩ := w731227
  have w319398 : C' ∈ v932612 (T.w375917 Y k' q g).boundary
      (w488380 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary) := And.left (And.right w239094)
  have w055549 : ((T.w375917 Y k' q g).mult : ℕ∞) ≤
      w477513 (T.w375917 Y k' q g).ideal C' := And.right (And.right w239094)
  have hex : ∃ B : Finset (Fin T.boundary.length),
      Finset.image (w449067 T Y k' q g) B =
          w488380 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
            (T.w375917 Y k' q g).boundary ∧
        B.card = (w488380 (T.w375917 Y k' q g).ideal
          (T.w375917 Y k' q g).mult (T.w375917 Y k' q g).boundary).card := by
    refine ⟨Finset.image (w829517 T Y k' q g)
      (w488380 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary), ?_, ?_⟩
    · rw [Finset.image_image]
      have hcomp : (w449067 T Y k' q g) ∘ (w829517 T Y k' q g) = id :=
        funext (w151969 T Y k' q g)
      rw [hcomp, Finset.image_id]
    · exact Finset.card_image_of_injective _ (w982471 T Y k' q g)
  obtain ⟨B, w828949, w314780⟩ := hex
  have w597214 : C' ∈ v932612 (T.w375917 Y k' q g).boundary
      (Finset.image (w449067 T Y k' q g) B) := by
    rw [w828949]
    exact w319398
  obtain ⟨C, hC, -, w105683⟩ := hP.w718467 B C' w597214
  have w138984 : w477513 (T.w375917 Y k' q g).ideal C' = w477513 T.ideal C :=
    w510204 T Y k' q g hP B C' C w597214 hC w105683
  have w382820 : B.card = w814858 T.ideal T.mult T.boundary := by
    rw [w314780, w473536 w012606 hT' w918091]
    exact heq.symm
  have w518732 : (T.mult : ℕ∞) ≤ w477513 T.ideal C := by
    rw [← w138984]
    exact w055549
  have w856187 : w477513 T.ideal C = w265872 T.ideal T.mult T.boundary := by
    rw [← w138984, w949029]
    exact w835561
  have w755832 : w912014 T.ideal T.mult T.boundary B :=
    Exists.intro C (And.intro (And.intro w382820 (And.intro hC w518732)) w856187)
  have w033101 := And.right w835895 B w755832
  have w217862 : w797292 (w488380 (T.w375917 Y k' q g).ideal
      (T.w375917 Y k' q g).mult (T.w375917 Y k' q g).boundary) =
      w797292 B := by
    rw [← w828949]
    exact w370693 T Y k' q g B
  rcases trichotomous_of (List.Lex (· < ·))
      (w797292 (w488380 T.ideal T.mult T.boundary))
      (w797292 (w488380 (T.w375917 Y k' q g).ideal
        (T.w375917 Y k' q g).mult (T.w375917 Y k' q g).boundary)) with
    w371607 | w801035 | w371607
  · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨w835561.symm, w371607⟩⟩)
  · exact Or.inr ⟨heq, w835561.symm, w801035⟩
  · rw [w217862] at w371607
    exact absurd w371607 w033101

theorem w623422 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (h : w797292 (w488380 T.ideal T.mult T.boundary) =
      w797292 (w488380 (T.w375917 Y k' q g).ideal
        (T.w375917 Y k' q g).mult (T.w375917 Y k' q g).boundary)) :
    w488380 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary =
      Finset.image (w449067 T Y k' q g) (w488380 T.ideal T.mult T.boundary) := by
  apply Finset.ext
  intro j'
  constructor
  · intro hj'
    have hmem : ((j' : ℕ)) ∈ w797292 (w488380 (T.w375917 Y k' q g).ideal
        (T.w375917 Y k' q g).mult (T.w375917 Y k' q g).boundary) :=
      (w932174 _ _).2 ⟨j', hj', rfl⟩
    rw [← h] at hmem
    obtain ⟨j, hj, w107972⟩ := (w932174 _ _).1 hmem
    refine Finset.mem_image.2 ⟨j, hj, ?_⟩
    apply Fin.val_injective
    rw [w369894]
    exact w107972
  · intro hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
    have hmem : ((j : ℕ)) ∈ w797292 (w488380 T.ideal T.mult T.boundary) :=
      (w932174 _ _).2 ⟨j, hj, rfl⟩
    rw [h] at hmem
    obtain ⟨w367541, hj2, w107972⟩ := (w932174 _ _).1 hmem
    have w936114 : w367541 = w449067 T Y k' q g j := by
      apply Fin.val_injective
      rw [w369894]
      exact w107972
    rwa [w936114] at hj2

private theorem w801592 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J J' : Finset (Fin L.length)) (𝒞 𝒞' : Set (Set ↥Y)) (w513829 : J = J') (h𝒞 : 𝒞 = 𝒞')
    (w825371 : IsOpen (⇑(w265349 L J).subschemeι ⁻¹' ⋃₀ 𝒞))
    (w704327 : IsOpen (⇑(w265349 L J').subschemeι ⁻¹' ⋃₀ 𝒞')) :
    w890471 L J 𝒞 w825371 = w890471 L J' 𝒞' w704327 := by
  subst w513829
  subst h𝒞
  rfl

theorem w435569 (w012606 : w565862.{u}) (T : w933046.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : w006461 T)
    (hT' : w006461 (T.w375917 Y k' q g))
    (hP : w640592 T Y k' q g)
    (w159613 : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary = w814858 T.ideal T.mult T.boundary)
    (hmax : w265872 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary = w265872 T.ideal T.mult T.boundary)
    (hch : w488380 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary =
      Finset.image (w449067 T Y k' q g) (w488380 T.ideal T.mult T.boundary)) :
    w842287 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary =
      (w842287 T.ideal T.mult T.boundary).comap g := by
  by_cases h0 : w814858 T.ideal T.mult T.boundary = 0
  · have w918091 : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary = 0 := by rw [w159613]; exact h0
    rw [w046162 _ _ _ w918091]
    rw [w046162 _ _ _ h0]
    exact (Scheme.IdealSheafData.comap_top g).symm
  · have w918091 : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary ≠ 0 := by rw [w159613]; exact h0
    obtain ⟨w704327, heq⟩ := hP.w879711 (w488380 T.ideal T.mult T.boundary)
      (w833911 T.ideal T.mult T.boundary)
      (w023270 T.ideal T.mult T.boundary)
      (w249848 w012606 hT)
    have w978939 : w833911 (T.w375917 Y k' q g).ideal
          (T.w375917 Y k' q g).mult (T.w375917 Y k' q g).boundary =
        {C' | C' ∈ v932612 (T.w375917 Y k' q g).boundary
            (Finset.image (w449067 T Y k' q g) (w488380 T.ideal T.mult T.boundary)) ∧
          ∃ C ∈ w833911 T.ideal T.mult T.boundary, Set.MapsTo (⇑g) C' C} := by
      ext C'
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hmem
        obtain ⟨w000358, w949029⟩ := (w226698 _ _ _ C').1 hmem
        obtain ⟨w554222, w319398, w055549⟩ := w000358
        rw [hch] at w319398
        refine ⟨w319398, ?_⟩
        obtain ⟨C, hC, hmaps, hgen⟩ :=
          hP.w718467 (w488380 T.ideal T.mult T.boundary) C' w319398
        have w472461 : w477513 (T.w375917 Y k' q g).ideal C' = w477513 T.ideal C :=
          w510204 T Y k' q g hP
            (w488380 T.ideal T.mult T.boundary) C' C w319398 hC hgen
        refine ⟨C, (w226698 _ _ _ C).2
          ⟨⟨w473536 w012606 hT h0, hC, ?_⟩, ?_⟩, hmaps⟩
        · rw [← w472461]
          exact w055549
        · rw [← w472461, w949029]
          exact hmax
      · rintro ⟨w319398, C, w486946, hmaps⟩
        obtain ⟨w951153, w486666⟩ := (w226698 _ _ _ C).1 w486946
        obtain ⟨w332771, w485066, w518732⟩ := w951153
        obtain ⟨C₀, hC₀, w991942, hgen⟩ :=
          hP.w718467 (w488380 T.ideal T.mult T.boundary) C' w319398
        obtain ⟨x, hx⟩ := (w740098 w319398).nonempty
        have w305845 : C₀ = C := by
          by_contra w713276
          exact Set.disjoint_left.1
            (w012606.w128384 T hT.valid _ C₀ hC₀ C w485066 w713276) (w991942 hx) (hmaps hx)
        have w472461 : w477513 (T.w375917 Y k' q g).ideal C' = w477513 T.ideal C₀ :=
          w510204 T Y k' q g hP
            (w488380 T.ideal T.mult T.boundary) C' C₀ w319398 hC₀ hgen
        refine (w226698 _ _ _ C').2
          ⟨⟨w473536 w012606 hT' w918091, ?_, ?_⟩, ?_⟩
        · rw [hch]
          exact w319398
        · rw [w472461, w305845]
          exact w518732
        · rw [w472461, w305845, w486666]
          exact hmax.symm
    rw [w525109 w012606 hT' w918091,
      w525109 w012606 hT h0, heq]
    exact w801592 _ _ _ _ _ hch w978939 _ _

theorem w913814 (w012606 : w565862.{u}) (T : w933046.{u})
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    (hT : w006461 T)
    (hT' : w006461 (T.w140027 Y q g))
    (hP : w640592 T Y T.base q g)
    (w159613 : w814858 (T.w140027 Y q g).ideal (T.w140027 Y q g).mult
        (T.w140027 Y q g).boundary = w814858 T.ideal T.mult T.boundary)
    (hmax : w265872 (T.w140027 Y q g).ideal (T.w140027 Y q g).mult
        (T.w140027 Y q g).boundary = w265872 T.ideal T.mult T.boundary)
    (hch : w488380 (T.w140027 Y q g).ideal (T.w140027 Y q g).mult
        (T.w140027 Y q g).boundary =
      Finset.image (w577281 T Y q g) (w488380 T.ideal T.mult T.boundary)) :
    w842287 (T.w140027 Y q g).ideal (T.w140027 Y q g).mult
        (T.w140027 Y q g).boundary =
      (w842287 T.ideal T.mult T.boundary).comap g := by
  have w944431 : w006461 (T.w375917 Y T.base q g) := by
    rw [w933046.w853041 T Y q g]
    exact hT'
  exact w435569 w012606 T Y T.base q g hT w944431 hP w159613 hmax hch

theorem w028506 (w012606 : w565862.{u}) (T : w933046.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : w006461 T)
    (hT' : w006461 (T.w375917 Y k' q g))
    (hP : w640592 T Y k' q g)
    (h0 : w814858 T.ideal T.mult T.boundary ≠ 0)
    (w036682 : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
             (T.w375917 Y k' q g).boundary = 0 ∨
        (v233583 T.ideal T.mult T.boundary).v574918
          (v233583 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
            (T.w375917 Y k' q g).boundary)) :
    (w842287 T.ideal T.mult T.boundary).comap g = ⊤ := by
  refine w764008 g (w842287 T.ideal T.mult T.boundary) ?_
  intro y hy
  have hmem : g y ∈ w970183 T.ideal T.mult T.boundary := by
    rw [← w927588 w012606 hT h0]
    exact hy
  rw [w016026, Set.mem_sUnion] at hmem
  obtain ⟨C, w486946, w639582⟩ := hmem
  obtain ⟨w951153, w486666⟩ :=
    (w226698 T.ideal T.mult T.boundary C).1 w486946
  obtain ⟨-, w402071, w518732⟩ := w951153
  obtain ⟨C', w168099, -, hgen⟩ :=
    hP.w228652 (w488380 T.ideal T.mult T.boundary) C w402071 y w639582
  have w138984 : w477513 (T.w375917 Y k' q g).ideal C' = w477513 T.ideal C :=
    w510204 T Y k' q g hP
      (w488380 T.ideal T.mult T.boundary) C' C w168099 w402071 hgen
  have hinj : Function.Injective (w449067 T Y k' q g) :=
    (w527178 T Y k' q g).injective
  have w439582 : (Finset.image (w449067 T Y k' q g)
      (w488380 T.ideal T.mult T.boundary)).card
      = w814858 T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ hinj]
    exact w473536 w012606 hT h0
  have w055549 : ((T.w375917 Y k' q g).mult : ℕ∞)
      ≤ w477513 (T.w375917 Y k' q g).ideal C' := by
    rw [w138984]
    exact w518732
  have w239094 : w549788 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
      (T.w375917 Y k' q g).boundary (w814858 T.ideal T.mult T.boundary)
      (Finset.image (w449067 T Y k' q g) (w488380 T.ideal T.mult T.boundary)) C' :=
    ⟨w439582, w168099, w055549⟩
  have w313712 : 1 ≤ w814858 T.ideal T.mult T.boundary := Nat.pos_of_ne_zero h0
  have hspec := w539173 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
      (T.w375917 Y k' q g).boundary
      ⟨w814858 T.ideal T.mult T.boundary, w313712,
        Finset.image (w449067 T Y k' q g) (w488380 T.ideal T.mult T.boundary), C',
        w239094⟩
  have hle : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
      (T.w375917 Y k' q g).boundary ≤ w814858 T.ideal T.mult T.boundary :=
    hspec.2.2 _ w313712 _ _ w239094
  have w118689 := hspec.1
  rcases w036682 with w579418 | hlt
  · omega
  rw [w896393] at hlt
  have w918091 : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
      (T.w375917 Y k' q g).boundary ≠ 0 := by omega
  rcases hlt with hml | ⟨w835561, w220781⟩
  · omega
  have w114672 : w549788 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
      (T.w375917 Y k' q g).boundary
      (w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary)
      (Finset.image (w449067 T Y k' q g) (w488380 T.ideal T.mult T.boundary)) C' := by
    rw [← w835561]
    exact w239094
  have w949029 : w477513 (T.w375917 Y k' q g).ideal C'
      = w265872 T.ideal T.mult T.boundary := by
    rw [w138984]
    exact w486666
  rcases w220781 with hmax | ⟨w852743, w371607⟩
  · have hb := (w259122 w012606 hT' w918091).2.1 _ _ w114672
    rw [w949029] at hb
    exact absurd hmax (not_lt.mpr hb)
  have w113067 : w912014 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
      (T.w375917 Y k' q g).boundary
      (Finset.image (w449067 T Y k' q g) (w488380 T.ideal T.mult T.boundary)) :=
    ⟨C', w114672, w949029.trans w852743⟩
  have hnot := (w590766 w012606 hT' w918091).2 _ w113067
  rw [w370693 T Y k' q g (w488380 T.ideal T.mult T.boundary)] at hnot
  exact hnot w371607

theorem w790904 (w012606 : w565862.{u})
    (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (hT : w006461 T)
    (hT' : w006461 (T.w375917 Y k' q g))
    (hP : w640592 T Y k' q g)
    (htop : (w842287 T.ideal T.mult T.boundary).comap g = ⊤) :
    (v233583 T.ideal T.mult T.boundary).v574918
        (v233583 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
          (T.w375917 Y k' q g).boundary) ∨
      w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
        (T.w375917 Y k' q g).boundary = 0 := by
  by_cases w918091 : w814858 (T.w375917 Y k' q g).ideal (T.w375917 Y k' q g).mult
      (T.w375917 Y k' q g).boundary = 0
  · exact Or.inr w918091
  refine Or.inl ?_
  rcases w923190 w012606 T Y k' q g hT hT' hP with h | hle
  · exact absurd h w918091
  rcases (w142768 T.ideal T.mult T.boundary (T.w375917 Y k' q g).ideal
      (T.w375917 Y k' q g).mult (T.w375917 Y k' q g).boundary).mp hle with
    hlt | ⟨w159613, hmax, w217862⟩
  · exact hlt
  exfalso
  have hch := w623422 T Y k' q g w217862
  have hc := w435569 w012606 T Y k' q g hT hT' hP w159613.symm hmax.symm hch
  rw [htop] at hc
  exact w835321 w012606 hT' w918091 hc

theorem w635366 (w012606 : w565862.{u})
    (H : ∀ (T : w933046.{u}), w006461 T →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
        w006461 (T.w140027 Y q h) →
        w640592 T Y T.base q h) :
    w142085.{u} := by
  intro T hT Y q h w387345 hq hT'
  have : AlgebraicGeometry.Smooth h := w387345
  have w944431 : w006461 (T.w375917 Y T.base q h) := by
    rw [w933046.w853041 T Y q h]
    exact hT'
  have hP : w640592 T Y T.base q h := H T hT Y q h hq hT'
  refine ⟨w923190 w012606 T Y T.base q h hT w944431 hP, ?_, ?_⟩
  · rintro ⟨hrank, w012739, w580314⟩
    have w159613 : w814858 (T.w375917 Y T.base q h).ideal (T.w375917 Y T.base q h).mult
        (T.w375917 Y T.base q h).boundary = w814858 T.ideal T.mult T.boundary := hrank.symm
    have hmax : w265872 (T.w375917 Y T.base q h).ideal (T.w375917 Y T.base q h).mult
        (T.w375917 Y T.base q h).boundary = w265872 T.ideal T.mult T.boundary := w012739.symm
    have hch : w488380 (T.w375917 Y T.base q h).ideal
        (T.w375917 Y T.base q h).mult (T.w375917 Y T.base q h).boundary =
        Finset.image (w449067 T Y T.base q h) (w488380 T.ideal T.mult T.boundary) :=
      w623422 T Y T.base q h w580314
    exact w435569 w012606 T Y T.base q h hT w944431 hP w159613 hmax hch
  · intro htop
    exact w790904 w012606 T Y T.base q h hT w944431 hP htop

end w067216

end w947660

end
