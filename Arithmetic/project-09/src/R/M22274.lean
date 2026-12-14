import Mathlib
import R.M09175
import R.M47406
import R.M43716
import R.M66304
import R.M68617
import R.M78761
import R.M82921
import R.M86799
import R.M73645
import R.M97060
import R.M37355
import R.M17658
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w360123 {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens) :
    w360251 (I * J) U = w360251 I U * w360251 J U :=
  Scheme.IdealSheafData.w918994 I J U.ι

private theorem w827132 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U) :
    (π.resLE U V hV ≫ c.map) ≫ w382548 k m = V.ι ≫ (π ≫ p) := by
  have h1 : π.resLE U V hV ≫ U.ι = V.ι ≫ π := by simp
  rw [Category.assoc, c.w876678, ← Category.assoc, h1, Category.assoc]

private theorem w748252 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    AlgebraicGeometry.Etale (π.resLE U V hV ≫ c.map) := by
  have := he
  have := c.w790410
  infer_instance

def w624375.w163358 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) : w624375 (π ≫ p) V m where
  map := π.resLE U V hV ≫ c.map
  w876678 := w827132 p π c V hV
  w790410 := w748252 p π c V hV he

theorem w624375.w792879 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    (w624375.w163358 p π c V hV he).map = π.resLE U V hV ≫ c.map := rfl

theorem w624375.w019240 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) (S : Finset (Fin m)) :
    (w624375.w163358 p π c V hV he).w230504 S =
      (c.w230504 S).comap (π.resLE U V hV) := by
  rw [w624375.w165618, w624375.w165618, w624375.w792879,
    Scheme.IdealSheafData.comap_comp]

theorem w217346 {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (A B : X.IdealSheafData) (hA : w208929 p A) (hB : w208929 p B)
    (hAB : Disjoint (A.support : Set X) (B.support : Set X)) :
    w208929 p (A * B) := by
  refine w426211 (p := p) (A * B) ?_
  intro x
  by_cases hxA : x ∈ A.support
  · have hxB : x ∉ B.support := fun h => Set.disjoint_left.mp hAB hxA h
    obtain ⟨U, m, c, j, hxU, hAU⟩ :=
      w087100 p A hA x hxA
    refine ⟨U ⊓ B.support.compl, ⟨hxU, hxB⟩, m, c.v243971 inf_le_left, Or.inr ⟨j, ?_⟩⟩
    have w229375 : w360251 B (U ⊓ B.support.compl) = ⊤ := by
      refine (w914894 ..).mpr ?_
      intro y hy
      exact hy.2
    have hc := w575961 (U := U) (V := U ⊓ B.support.compl)
      inf_le_left c A {j} hAU
    rw [w360123, w229375, Scheme.IdealSheafData.mul_top, hc]
  · by_cases hxB : x ∈ B.support
    · obtain ⟨U, m, c, j, hxU, w873894⟩ :=
        w087100 p B hB x hxB
      refine ⟨U ⊓ A.support.compl, ⟨hxU, hxA⟩, m, c.v243971 inf_le_left, Or.inr ⟨j, ?_⟩⟩
      have w061939 : w360251 A (U ⊓ A.support.compl) = ⊤ := by
        refine (w914894 ..).mpr ?_
        intro y hy
        exact hy.2
      have hc := w575961 (U := U) (V := U ⊓ A.support.compl)
        inf_le_left c B {j} w873894
      rw [w360123, w061939, Scheme.IdealSheafData.top_mul, hc]
    · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
        w575558 p x (A.support.compl ⊓ B.support.compl) ⟨hxA, hxB⟩
      refine ⟨U, hxU, m, c, Or.inl ?_⟩
      have w827516 : w360251 A (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (w914894 ..).mpr ?_
        intro y hy
        exact hy.1
      have w552847 : w360251 B (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (w914894 ..).mpr ?_
        intro y hy
        exact hy.2
      have w061939 : w360251 A U = ⊤ := w723250 A hUW w827516
      have w229375 : w360251 B U = ⊤ := w723250 B hUW w552847
      rw [w360123, w061939, w229375, Scheme.IdealSheafData.mul_top]

private theorem w707907 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (B : X.IdealSheafData) (V : X'.Opens) (hV : ∀ y : X', y ∈ V → π.base y ∉ B.support) :
    w360251 (B.comap π) V = ⊤ := by
  have hcc : B.comap (V.ι ≫ π) = (B.comap π).comap V.ι := by
    rw [Scheme.IdealSheafData.comap_comp]
  have htop : B.comap (V.ι ≫ π) = ⊤ := by
    refine w764008 (V.ι ≫ π) B ?_
    intro y
    have hy : V.ι.base y ∈ Set.range V.ι.base := Set.mem_range_self y
    rw [Scheme.Opens.range_ι] at hy
    have h2 : π.base (V.ι.base y) ∉ B.support := hV _ hy
    simpa using h2
  rw [w830706, ← hcc]
  exact htop

theorem w112207 {X X' : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X' ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (Z B : X.IdealSheafData)
    (hπ : w718279 π Z) (hB : w208929 p B)
    (w892869 : Disjoint (Z.support : Set X) (B.support : Set X)) :
    w208929 (π ≫ p) (B.comap π) := by
  refine w426211 (B.comap π) ?_
  intro x'
  by_cases hx : π.base x' ∈ B.support
  · obtain ⟨U, m, c, j, hxU, w873894⟩ :=
      w087100 p B hB (π.base x') hx
    have w859824 : π.base x' ∉ Z.support := fun w512847 => (Set.disjoint_left.mp w892869 w512847) hx
    have w571209 : (U ⊓ Z.support.compl : X.Opens) ≤ U := inf_le_left
    have w508026 : ∀ y : X, y ∈ (U ⊓ Z.support.compl : X.Opens) → y ∉ Z.support :=
      fun y hy => hy.2
    have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl : X.Opens)) :=
      w810514 hπ (U ⊓ Z.support.compl : X.Opens) w508026
    have w822071 : IsIso (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := by
      rw [Scheme.Hom.resLE_eq_morphismRestrict]
      exact hiso
    have he : AlgebraicGeometry.Etale (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := inferInstance
    have hxV : x' ∈ (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) := ⟨hxU, w859824⟩
    refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens), hxV, m,
      w624375.w163358 p π (c.v243971 w571209)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl he, Or.inr ⟨j, ?_⟩⟩
    rw [w624375.w019240,
      w946488 π B (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl,
      w575961 w571209 c B {j} w873894]
  · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
      w575558 (π ≫ p) x' (π ⁻¹ᵁ B.support.compl) hx
    refine ⟨U, hxU, m, c, Or.inl ?_⟩
    refine w707907 π B U ?_
    intro y hy
    have hy' : y ∈ π ⁻¹ᵁ B.support.compl := hUW hy
    exact hy'

theorem w179992 {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z A B : X.IdealSheafData)
    (w182151 : Disjoint (B.support : Set X) (Z.support : Set X)) :
    w138317 π Z (A * B) = w138317 π Z A * B.comap π := by
  have w401894 : QuasiCompact (w547425 π Z (A * B)) :=
    w947660.w440212 π Z (A * B)
  have w004919 : QuasiCompact (w547425 π Z A) :=
    w947660.w440212 π Z A
  refine w133505 _ _ ?_
  intro x
  by_cases hx : π.base x ∈ Z.support
  · have hxB : π.base x ∉ B.support := fun hB => (Set.disjoint_left.mp w182151 hB) hx
    refine ⟨π ⁻¹ᵁ B.support.compl, ?_, ?_⟩
    · exact hxB
    · have w552039 : ∀ y : X', y ∈ π ⁻¹ᵁ B.support.compl → π.base y ∉ B.support := by
        intro y hy
        exact hy
      have w229375 : w360251 (B.comap π) (π ⁻¹ᵁ B.support.compl) = ⊤ :=
        w707907 π B _ w552039
      have w913501 : B.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) = ⊤ := by
        rw [Scheme.IdealSheafData.comap_comp]
        exact w229375
      have hD : (A * B).comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π)
          = A.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) := by
        rw [Scheme.IdealSheafData.w918994, w913501, Scheme.IdealSheafData.mul_top]
      rw [w360123, w229375, Scheme.IdealSheafData.mul_top,
        w446271 π Z (A * B) (π ⁻¹ᵁ B.support.compl),
        w446271 π Z A (π ⁻¹ᵁ B.support.compl)]
      exact w202412 _ _ Z (A * B) Z A rfl hD
  · refine ⟨π ⁻¹ᵁ Z.support.compl, ?_, ?_⟩
    · exact hx
    · have w552039 : ∀ y : X', y ∈ π ⁻¹ᵁ Z.support.compl → π.base y ∉ Z.support := by
        intro y hy
        exact hy
      rw [w034412 π Z (A * B) _ w552039,
        Scheme.IdealSheafData.w918994, w360123, w360123,
        w034412 π Z A _ w552039]

end w947660

end
