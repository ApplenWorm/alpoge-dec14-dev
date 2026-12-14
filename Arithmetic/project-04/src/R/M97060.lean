import Mathlib
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

abbrev w360251 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    U.toScheme.IdealSheafData :=
  I.comap U.ι

theorem w830706 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    w360251 I U = I.comap U.ι := rfl

theorem w914894 {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.Opens) :
    w360251 I U = ⊤ ↔ ∀ x : X, x ∈ U → x ∉ I.support := by
  have hbot : ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) = ∅ := rfl
  have w227190 : ∀ A : TopologicalSpace.Closeds U.toScheme,
      (A = ⊥ ↔ ∀ y : U.toScheme, y ∉ A) := by
    intro A
    constructor
    · rintro rfl y hy
      have hy' : y ∈ ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) := hy
      rw [hbot] at hy'
      exact hy'
    · intro w264725
      have hA : (A : Set U.toScheme) = ∅ :=
        Set.Subset.antisymm (fun y hy => absurd hy (w264725 y)) (Set.empty_subset _)
      exact SetLike.coe_injective (hA.trans hbot.symm)
  have key : ∀ (x : X) (hx : x ∈ U),
      ((⟨x, hx⟩ : U.toScheme) ∈ (I.comap U.ι).support ↔ x ∈ I.support) := by
    intro x hx
    simp only [Scheme.IdealSheafData.support_comap]
    rfl
  rw [w830706]
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, w227190]
  constructor
  · intro h x hx hmem
    exact h ⟨x, hx⟩ ((key x hx).mpr hmem)
  · rintro h ⟨x, hx⟩ hy
    exact h x hx ((key x hx).mp hy)

theorem w125619 {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.Opens} (h : V ≤ U) :
    w360251 I V = (w360251 I U).comap (X.homOfLE h) := by
  have hcomp : X.homOfLE h ≫ U.ι = V.ι := by simp
  show I.comap V.ι = (I.comap U.ι).comap (X.homOfLE h)
  rw [← Scheme.IdealSheafData.comap_comp, hcomp]

theorem w825490 {X : Scheme.{u}} {I J : X.IdealSheafData} {U V : X.Opens}
    (h : V ≤ U) (hU : w360251 I U = w360251 J U) :
    w360251 I V = w360251 J V := by
  rw [w125619 I h,
    w125619 J h, hU]

theorem w946488 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    w360251 (I.comap f) V = (w360251 I U).comap (f.resLE U V h) := by
  have hcomp : f.resLE U V h ≫ U.ι = V.ι ≫ f := by simp
  show (I.comap f).comap V.ι = (I.comap U.ι).comap (f.resLE U V h)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]

abbrev w739916 {X : Scheme.{u}} (I : X.IdealSheafData) : TopologicalSpace.Closeds X :=
  I.support

theorem w754454 {X : Scheme.{u}} (I : X.IdealSheafData) :
    w739916 I = I.support := rfl

def w239683 {X : Scheme.{u}} (I J : X.IdealSheafData) : Prop := I ≤ J

theorem w298017 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    w239683 I J ↔ I ≤ J := Iff.rfl

theorem w413375 {X : Scheme.{u}} (I : X.IdealSheafData) : w239683 I I :=
  le_refl I

theorem w974576 {X : Scheme.{u}} (I : X.IdealSheafData) : w239683 I ⊤ :=
  le_top

def w378854 {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X)

theorem w027300 {X : Scheme.{u}} (I : X.IdealSheafData) :
    w378854 I ↔ ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X) :=
  Iff.rfl

def w208929 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  w700544 D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p)

theorem w887372 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) :
    w208929 p D ↔
      w700544 D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p) :=
  Iff.rfl

abbrev w517865 (k : Type u) [Field k] (m : ℕ) : Scheme.{u} :=
  AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))

abbrev w382548 (k : Type u) [Field k] (m : ℕ) :
    w517865 k m ⟶ Spec (CommRingCat.of k) :=
  (w517865 k m ↘ Spec (CommRingCat.of k))

structure w624375 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) : Type u where
  map : U.toScheme ⟶ w517865 k m
  w876678 : map ≫ w382548 k m = U.ι ≫ p
  w790410 : AlgebraicGeometry.Etale map

def w774289 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (w517865 k m).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.span
      ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
        (S : Set (Fin m))))

theorem w583822 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    w774289 k m S =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span
          ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
            (S : Set (Fin m)))) := rfl

def w624375.w230504 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (S : Finset (Fin m)) : U.toScheme.IdealSheafData :=
  (w774289 k m S).comap c.map

theorem w624375.w165618 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (S : Finset (Fin m)) :
    c.w230504 S = (w774289 k m S).comap c.map := rfl

def w914489 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (x : X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : w624375 p U m) (a : ℕ → Option (Fin m)),
    (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
    (∀ i, ∀ h : i < E.length, a i = none → w360251 (E[i]'h) U = ⊤) ∧
    (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      w360251 (E[i]'h) U = c.w230504 {t})

def w059955 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) : Prop :=
  (∀ D ∈ E, w208929 p D) ∧ ∀ x : X, w914489 p E x

theorem w992416 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) :
    w059955 p E ↔
      (∀ D ∈ E, w208929 p D) ∧ ∀ x : X, w914489 p E x :=
  Iff.rfl

def w537593 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) : Prop :=
  ∀ x ∈ Z.support,
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : w624375 p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → w360251 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        w360251 (E[i]'h) U = c.w230504 {t}) ∧
      w360251 Z U = c.w230504 S

theorem w831326 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    w537593 p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : w624375 p U m) (a : ℕ → Option (Fin m))
          (S : Finset (Fin m)),
          (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
          (∀ i, ∀ h : i < E.length, a i = none → w360251 (E[i]'h) U = ⊤) ∧
          (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
            w360251 (E[i]'h) U = c.w230504 {t}) ∧
          w360251 Z U = c.w230504 S :=
  Iff.rfl

theorem w537593.w196662 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData} (h : w537593 p Z E) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : w624375 p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → w360251 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        w360251 (E[i]'h) U = c.w230504 {t}) ∧
      w360251 Z U = c.w230504 S :=
  h x hx

theorem w009654 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    w537593 p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : w624375 p U m) (S : Finset (Fin m)),
          w360251 Z U = c.w230504 S ∧
          ∃ a : ℕ → Option (Fin m),
            (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
            (∀ i, ∀ h : i < E.length, a i = none → w360251 (E[i]'h) U = ⊤) ∧
            (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
              w360251 (E[i]'h) U = c.w230504 {t}) := by
  constructor
  · intro h x hx
    obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
    exact ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩
  · intro h x hx
    obtain ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩ := h x hx
    exact ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩

theorem w954014 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData}
    (h : ∀ x ∈ Z.support,
      ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : w624375 p U m) (a : ℕ → Option (Fin m))
        (S : Finset (Fin m)),
        (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
        (∀ i, ∀ h : i < E.length, a i = none → w360251 (E[i]'h) U = ⊤) ∧
        (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
          w360251 (E[i]'h) U = c.w230504 {t}) ∧
        w360251 Z U = c.w230504 S) :
    w537593 p Z E :=
  h

theorem w418904 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : w624375 p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → w360251 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        w360251 (E[i]'h) U = c.w230504 {t})) :
    w914489 p E x :=
  h

theorem w914489.w196662 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : w914489 p E x) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : w624375 p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → w360251 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        w360251 (E[i]'h) U = c.w230504 {t}) :=
  h

theorem w537593.w400040 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {H : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : w537593 p Z (H :: E)) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : w624375 p U m) (S : Finset (Fin m))
      (aH : Option (Fin m)) (a : ℕ → Option (Fin m)),
      w360251 Z U = c.w230504 S ∧
      (aH = none → w360251 H U = ⊤) ∧
      (∀ t : Fin m, aH = some t → w360251 H U = c.w230504 {t}) ∧
      (∀ i, ∀ h : i < E.length, a i = none → w360251 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        w360251 (E[i]'h) U = c.w230504 {t}) ∧
      (∀ i < E.length, ∀ t : Fin m, a i = some t → aH ≠ some t) ∧
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) := by
  obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
  have w579418 : 0 < (H :: E).length := by simp
  refine ⟨U, hU, m, c, S, a 0, fun i => a (i + 1), h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hres := h2 0 w579418 h0
    simpa using hres
  · intro t ht
    have hres := h3 0 w579418 t ht
    simpa using hres
  · intro i hi hni
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h2 (i + 1) hi' hni
    simpa using hres
  · intro i hi t ht
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h3 (i + 1) hi' t ht
    simpa using hres
  · intro i hi t ht hc
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' 0 w579418 t ht hc
    omega
  · intro i hi j hj t hti w271128
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hj' : j + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' (j + 1) hj' t hti w271128
    omega

theorem w914489.v118388 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    {x : X} (h : w914489 p (D :: L) x) : w914489 p [D] x := by
  obtain ⟨U, hU, m, c, a, h1, h2, h3⟩ := h
  have w579418 : 0 < (D :: L).length := by simp
  refine ⟨U, hU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi j hj t hti w271128
    simp only [List.length_singleton] at hi hj
    omega
  · intro i hi hni
    simp only [List.length_singleton] at hi
    have w802658 : i = 0 := by omega
    subst w802658
    have := h2 0 w579418 hni
    simpa using this
  · intro i hi t ht
    simp only [List.length_singleton] at hi
    have w802658 : i = 0 := by omega
    subst w802658
    have := h3 0 w579418 t ht
    simpa using this

theorem w059955.v118388 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    (h : w059955 p (D :: L)) : w059955 p [D] := by
  refine ⟨?_, fun x => (h.2 x).v118388⟩
  intro D' hD'
  simp only [List.mem_singleton] at hD'
  subst hD'
  exact h.1 D' (by simp)

end w947660
