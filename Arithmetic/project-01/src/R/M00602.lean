import Mathlib
import R.M92452
import R.M25534
import R.M73586
import R.M09965
import R.M68617
import R.M78761
import R.M86799
import R.M38065
import R.M97060
import R.M72361
import R.M97966
import R.M29553
import R.M18840
import R.M91027
import R.M10244
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w984142 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.v980632
  have w246726 := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι
  exact w246726.toIsEmbedding.toIsInducing.noetherianSpace

abbrev w289966 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
    connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult}

theorem w468945 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsClosed (w289966 T j hj) := by
  have := w984142 T hV j hj
  exact TopologicalSpace.NoetherianSpace.w610939
    ↥(T.boundary.get ⟨j, hj⟩).subscheme
    (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult)

theorem w291922 (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (w289966 T j hj)) :
    w027093.w411115 T j hj =
      w507003 (T.boundary.get ⟨j, hj⟩) ⟨w289966 T j hj, h⟩ :=
  w027093.w670516 T j hj h

theorem w668268 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (w289966 T j hj)) :
    w027093.w411115 T j hj = ⊤ :=
  w027093.w173681 T j hj h

theorem w826036 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    w208929 T.w011900 (T.boundary.get ⟨j, hj⟩) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  exact ((w992416 T.w011900 T.boundary).1 hV.w240350).1 _ hmem

theorem w240515 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    (((w027093.w411115 T j hj).support : Set ↥T.scheme)) ⊆ w185976 T.ideal T.mult := by
  by_cases h : IsOpen (w289966 T j hj)
  · have w005232 : IsClosed (((⟨w289966 T j hj, h⟩ :
        (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :
          Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)) := w468945 T hV j hj
    rw [w291922 T j hj h,
      w999010 (T.boundary.get ⟨j, hj⟩) ⟨w289966 T j hj, h⟩ w005232]
    rintro y ⟨x, hx, rfl⟩
    have hx' : connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' w185976 T.ideal T.mult := hx
    exact hx' mem_connectedComponent
  · rw [w668268 T j hj h]
    intro x hx
    have hx' : x ∈ (⊤ : T.scheme.IdealSheafData).support := hx
    rw [w784718] at hx'
    exact absurd (w708317 x) hx'

theorem w075417 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    Smooth ((w027093.w411115 T j hj).subschemeι ≫ T.w011900) := by
  have w582799 : AlgebraicGeometry.Smooth T.w011900 := hV.smooth
  by_cases h : IsOpen (w289966 T j hj)
  · have w387345 : AlgebraicGeometry.Smooth
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) :=
      ((w887372 T.w011900 (T.boundary.get ⟨j, hj⟩)).1
        (w826036 T hV j hj)).2
    rw [w291922 T j hj h]
    exact w673561 (T.boundary.get ⟨j, hj⟩)
      ⟨w289966 T j hj, h⟩ (w468945 T hV j hj) T.w011900
  · rw [w668268 T j hj h]
    exact ((w887372 T.w011900 (⊤ : T.scheme.IdealSheafData)).1
      (w026240 T.w011900)).2

theorem w830388 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) (x : ↥T.scheme)
    (hx : x ∈ (w027093.w411115 T j hj).support) :
    ∃ (U : T.scheme.Opens) (_ : x ∈ U) (n : ℕ) (c : w624375 T.w011900 U n)
      (a : ℕ → Option (Fin n)) (b : Fin n),
      a j = some b ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length), a i = none →
        w360251 (T.boundary.get ⟨i, hi⟩) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length) (t : Fin n), a i = some t →
        w360251 (T.boundary.get ⟨i, hi⟩) U = c.w230504 {t}) ∧
      (∀ (i i' : ℕ), i < T.boundary.length → i' < T.boundary.length →
        ∀ t : Fin n, a i = some t → a i' = some t → i = i') ∧
      w360251 (w027093.w411115 T j hj) U = c.w230504 {b} := by
  classical
  by_cases hopen : IsOpen (w289966 T j hj)
  · have w337674 : IsClosed (w289966 T j hj) := w468945 T hV j hj
    have hpre : w027093.w411115 T j hj =
        w507003 (T.boundary.get ⟨j, hj⟩)
          (⟨w289966 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :=
      w291922 T j hj hopen
    have h1 : x ∈ ((w507003 (T.boundary.get ⟨j, hj⟩)
        (⟨w289966 T j hj, hopen⟩ :
          (T.boundary.get ⟨j, hj⟩).subscheme.Opens)).support : Set ↥T.scheme) := by
      rw [← hpre]
      exact hx
    rw [w999010 (T.boundary.get ⟨j, hj⟩)
      (⟨w289966 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) w337674] at h1
    obtain ⟨U₀, w609518, hU₀⟩ := w157494 (T.boundary.get ⟨j, hj⟩)
      (⟨w289966 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) x h1
    obtain ⟨U₁, w240482, n, c, a, hinj, hnone, hsome⟩ :=
      (((w992416 T.w011900 T.boundary).1 hV.w240350).2 x).w196662
    have hUle : U₀ ⊓ U₁ ≤ U₁ := inf_le_right
    have hxU : x ∈ U₀ ⊓ U₁ := ⟨w609518, w240482⟩
    have w294372 : ((T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹ᵁ (U₀ ⊓ U₁)) ≤
        (⟨w289966 T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) := by
      intro y hy
      exact hU₀ hy.1
    have w121497 : w360251 (w027093.w411115 T j hj) (U₀ ⊓ U₁) =
        w360251 (T.boundary.get ⟨j, hj⟩) (U₀ ⊓ U₁) := by
      rw [hpre]
      exact w003548 _ _ w337674 _ w294372
    have w458926 : a j ≠ none := by
      intro haj
      have h2 : w360251 (T.boundary.get ⟨j, hj⟩) U₁ = ⊤ := by
        simpa only [List.get_eq_getElem] using hnone j hj haj
      have h3 : w360251 (w027093.w411115 T j hj) (U₀ ⊓ U₁) = ⊤ := by
        rw [w121497]
        exact w723250 _ hUle h2
      exact w762978 _ _ x hxU h3 hx
    have hsplit : ∀ o : Option (Fin n), o ≠ none → ∃ b : Fin n, o = some b := by
      intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some b => exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hsplit (a j) w458926
    refine ⟨U₀ ⊓ U₁, hxU, n, c.v243971 hUle, a, b, hb, ?_, ?_, ?_, ?_⟩
    · intro i hi hai
      refine w723250 _ hUle ?_
      simpa only [List.get_eq_getElem] using hnone i hi hai
    · intro i hi t hai
      refine w575961 hUle c _ {t} ?_
      simpa only [List.get_eq_getElem] using hsome i hi t hai
    · intro i i' hi hi' t h4 h5
      exact hinj i hi i' hi' t h4 h5
    · rw [w121497]
      refine w575961 hUle c _ {b} ?_
      simpa only [List.get_eq_getElem] using hsome j hj b hb
  · exfalso
    rw [w668268 T j hj hopen] at hx
    exact (w784718 (⊤ : T.scheme.IdealSheafData) x).1 hx
      (w708317 x)

theorem w033633 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    w700544 (w027093.w411115 T j hj) := by
  have w582799 : AlgebraicGeometry.Smooth T.w011900 := hV.smooth
  by_cases h : IsOpen (w289966 T j hj)
  · rw [w291922 T j hj h]
    exact w692460 (T.boundary.get ⟨j, hj⟩)
      ⟨w289966 T j hj, h⟩ (w468945 T hV j hj)
      (((w887372 T.w011900 (T.boundary.get ⟨j, hj⟩)).1
        (w826036 T hV j hj)).1)
  · rw [w668268 T j hj h]
    exact ((w887372 T.w011900 (⊤ : T.scheme.IdealSheafData)).1
      (w026240 T.w011900)).1

theorem w608603 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    w537593 T.w011900 (w027093.w411115 T j hj) T.boundary := by
  refine w954014 ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, w512847⟩ :=
    w830388 T hV j hj x hx
  refine ⟨U, hxU, n, c, a, {b}, ?_, ?_, ?_, w512847⟩
  · intro i hi i' hi' t hti w829122
    exact hinj i i' hi hi' t hti w829122
  · intro i hi hni
    exact hnone i hi hni
  · intro i hi t hti
    exact hsome i hi t hti

theorem w705145 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    w718279 (𝟙 T.scheme) (w027093.w411115 T j hj) :=
  w975457 _ (w033633 T hV j hj)

theorem w163476 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∃ J : T.scheme.IdealSheafData,
      w027093.w411115 T j hj ^ T.mult * J = T.ideal := by
  have := hV.v980632
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.w011900 := hV.smooth
  have hle : T.ideal ≤ w027093.w411115 T j hj ^ T.mult :=
    w545916 T.w011900 (w027093.w411115 T j hj) T.ideal T.boundary
      (w608603 T hV j hj) T.mult (w240515 T hV j hj)
  exact w700544.w601936
    ((w033633 T hV j hj).pow T.mult) hle

theorem w860688 :
    ∀ (T : w933046.{u}) (_ : T.v225906) (j : ℕ) (hj : j < T.boundary.length),
      (((w027093.w411115 T j hj).support : Set ↥T.scheme)) ⊆
        w185976 T.ideal T.mult :=
  fun T hV j hj => w240515 T hV j hj

theorem w985855 :
    ∀ (T : w933046.{u}) (_ : T.v225906) (j : ℕ) (hj : j < T.boundary.length),
      w718279 (𝟙 T.scheme) (w027093.w411115 T j hj) :=
  fun T hV j hj => w705145 T hV j hj

theorem w229475 :
    ∀ (T : w933046.{u}) (_ : T.v225906) (j : ℕ) (hj : j < T.boundary.length),
      Smooth ((w027093.w411115 T j hj).subschemeι ≫ T.w011900) :=
  fun T hV j hj => w075417 T hV j hj

theorem w999176 :
    ∀ (T : w933046.{u}) (_ : T.v225906) (j : ℕ) (hj : j < T.boundary.length),
      w537593 T.w011900 (w027093.w411115 T j hj) T.boundary :=
  fun T hV j hj => w608603 T hV j hj

theorem w311201 :
    ∀ (T : w933046.{u}) (_ : T.v225906)
      (_ : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) (j : ℕ)
      (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        w027093.w411115 T j hj ^ T.mult * J = T.ideal :=
  fun T hV _ j hj => w163476 T hV j hj

end w947660

end
