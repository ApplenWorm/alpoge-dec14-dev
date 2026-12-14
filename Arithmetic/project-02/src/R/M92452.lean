import Mathlib
import R.M17658
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace w947660

theorem w083687 {A B : CommRingCat.{u}} (e : A ≅ B) {x : A}
    (hx : x ∈ nonZeroDivisors A) : e.hom.hom x ∈ nonZeroDivisors B := by
  obtain ⟨hx1, hx2⟩ := mem_nonZeroDivisors_iff.mp hx
  have h2 : ∀ z : A, e.inv.hom (e.hom.hom z) = z := by
    intro z
    simp
  have h3 : ∀ y : B, e.hom.hom (e.inv.hom y) = y := by
    intro y
    simp
  have key : ∀ y : B, e.hom.hom x * y = 0 → y = 0 := by
    intro y hy
    have h1 : e.inv.hom (e.hom.hom x * y) = 0 := by rw [hy, map_zero]
    rw [map_mul, h2 x] at h1
    have h4 := hx1 _ h1
    rw [← h3 y, h4, map_zero]
  rw [mem_nonZeroDivisors_iff]
  refine ⟨key, fun y hy => key y ?_⟩
  rw [mul_comm]
  exact hy

private theorem w964832 (X : Scheme.{u}) (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ (U : X.Opens) ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact ⟨⟨V, hV⟩, hxV, hVW⟩

private theorem w466832 {Z : Scheme.{u}} (g : Z ⟶ Z) (hg : g = 𝟙 Z) (U : Z.Opens)
    (h : U ≤ g ⁻¹ᵁ U) : g.appLE U U h = 𝟙 _ := by
  subst hg
  simp [Scheme.Hom.appLE]
  exact (Category.id_comp _).trans (Z.presheaf.map_id _)

private theorem w131315 {A B : Scheme.{u}} (e : A ≅ B) (U : B.Opens) :
    U ≤ e.inv ⁻¹ᵁ (e.hom ⁻¹ᵁ U) := by
  intro y hy
  show e.hom.base (e.inv.base y) ∈ U
  have hb : e.hom.base (e.inv.base y) = y := by simp
  rw [hb]
  exact hy

private noncomputable def w012333 {A B : Scheme.{u}} (e : A ≅ B) (U : B.Opens) :
    Γ(B, U) ≅ Γ(A, e.hom ⁻¹ᵁ U) where
  hom := e.hom.appLE U (e.hom ⁻¹ᵁ U) le_rfl
  inv := e.inv.appLE (e.hom ⁻¹ᵁ U) U (w131315 e U)
  hom_inv_id := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact w466832 _ e.inv_hom_id U _
  inv_hom_id := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact w466832 _ e.hom_inv_id _ _

private theorem w928881 {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : w700544 I) : w700544 (I.comap (𝟙 X)) := by
  intro x
  obtain ⟨U, f, hxU, hf, w530436⟩ := hI x
  refine ⟨U, f, hxU, hf, ?_⟩
  rw [Scheme.IdealSheafData.w513275 I (𝟙 X) U U le_rfl,
    w466832 (𝟙 X) rfl (U : X.Opens) le_rfl, w530436]
  simp

theorem w262084 (X : Scheme.{u}) :
    w700544 (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨U, hxU, -⟩ := w964832 X x ⊤ trivial
  refine ⟨U, 1, hxU, one_mem _, ?_⟩
  simp

theorem w638898 {X X' : Scheme.{u}} (f : X' ⟶ X) :
    w700544 ((⊤ : X.IdealSheafData).comap f) := by
  intro x
  obtain ⟨U, hU, -⟩ := w964832 X (f.base x) ⊤ trivial
  obtain ⟨V, hV, hVU⟩ := w964832 X' x (f ⁻¹ᵁ (U : X.Opens)) hU
  refine ⟨V, 1, hV, one_mem _, ?_⟩
  have h1 : ((⊤ : X.IdealSheafData).ideal U) = ⊤ := by simp
  rw [Scheme.IdealSheafData.w513275 (⊤ : X.IdealSheafData) f U V hVU, h1,
    Ideal.map_top, Ideal.span_singleton_one]

theorem w700544.w619923 {X' X'' : Scheme.{u}} {J : X'.IdealSheafData}
    (w513829 : w700544 J) (e : X'' ≅ X') :
    w700544 (J.comap e.hom) := by
  intro x
  obtain ⟨U, f, hxU, hf, w073787⟩ := w513829 (e.hom.base x)
  refine ⟨⟨e.hom ⁻¹ᵁ (U : X'.Opens), IsAffineOpen.preimage_of_isIso U.2 e.hom⟩,
    (e.hom.appLE (U : X'.Opens) (e.hom ⁻¹ᵁ (U : X'.Opens)) le_rfl).hom f, hxU, ?_, ?_⟩
  · exact w947660.w083687 (w012333 e (U : X'.Opens)) hf
  · rw [Scheme.IdealSheafData.w513275 J e.hom U
      ⟨e.hom ⁻¹ᵁ (U : X'.Opens), IsAffineOpen.preimage_of_isIso U.2 e.hom⟩ le_rfl, w073787,
      Ideal.map_span, Set.image_singleton]

theorem w718279.w925933 {X X' : Scheme.{u}} {π : X' ⟶ X}
    {I : X.IdealSheafData} (h : w718279 π I) : w700544 (I.comap π) :=
  h.1

theorem w718279.v347657 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) (W : Scheme.{u}) (g : W ⟶ X) (hg : w700544 (I.comap g)) :
    ∃! k : W ⟶ X', k ≫ π = g :=
  h.2 W g hg

theorem w718279.v849161 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) {W : Scheme.{u}} {g : W ⟶ X} (hg : w700544 (I.comap g))
    {a b : W ⟶ X'} (ha : a ≫ π = g) (hb : b ≫ π = g) : a = b :=
  (h.2 W g hg).unique ha hb

theorem w718279.v542330 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) (hI : w700544 I) : IsIso π := by
  obtain ⟨s, hs, -⟩ := h.2 X (𝟙 X) (w928881 hI)
  refine ⟨⟨s, ?_, hs⟩⟩
  exact h.v849161 h.1 (by rw [Category.assoc, hs, Category.comp_id]) (Category.id_comp π)

theorem w718279.w468931 {X X' : Scheme.{u}} {π : X' ⟶ X}
    (h : w718279 π (⊤ : X.IdealSheafData)) : IsIso π :=
  h.v542330 (w262084 X)

theorem w975457 {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : w700544 I) : w718279 (𝟙 X) I := by
  constructor
  · rwa [Scheme.IdealSheafData.comap_id]
  · intro W g _
    refine ⟨g, Category.comp_id g, ?_⟩
    intro y hy
    rw [← hy, Category.comp_id]

theorem w718279.w725030 {X X₁ X₂ : Scheme.{u}} {π₁ : X₁ ⟶ X} {π₂ : X₂ ⟶ X}
    {I : X.IdealSheafData} (h₁ : w718279 π₁ I) (h₂ : w718279 π₂ I)
    {a b : X₁ ⟶ X₂} (ha : a ≫ π₂ = π₁) (hb : b ≫ π₂ = π₁) : a = b :=
  h₂.v849161 h₁.1 ha hb

theorem w718279.w332316 {X X₁ X₂ : Scheme.{u}} {π₁ : X₁ ⟶ X} {π₂ : X₂ ⟶ X}
    {I : X.IdealSheafData} (h₁ : w718279 π₁ I) (h₂ : w718279 π₂ I) :
    ∃ e : X₁ ≅ X₂, e.hom ≫ π₂ = π₁ := by
  obtain ⟨a, ha, -⟩ := h₂.2 X₁ π₁ h₁.1
  obtain ⟨b, hb, -⟩ := h₁.2 X₂ π₂ h₂.1
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · exact h₁.v849161 h₁.1 (by rw [Category.assoc, hb, ha]) (Category.id_comp π₁)
  · exact h₂.v849161 h₂.1 (by rw [Category.assoc, ha, hb]) (Category.id_comp π₂)

theorem w718279.w361433 {X X' X'' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) (e : X'' ≅ X') : w718279 (e.hom ≫ π) I := by
  have hcomp : I.comap (e.hom ≫ π) = (I.comap π).comap e.hom := by
    simp [Scheme.IdealSheafData.comap_comp]
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact h.1.w619923 e
  · intro W g hg
    obtain ⟨k, hk, hk'⟩ := h.2 W g hg
    refine ⟨k ≫ e.inv, ?_, ?_⟩
    · show (k ≫ e.inv) ≫ e.hom ≫ π = g
      rw [Category.assoc, ← Category.assoc e.inv e.hom π, e.inv_hom_id, Category.id_comp, hk]
    · intro m hm
      have hm' : m ≫ e.hom ≫ π = g := hm
      have w049095 : m ≫ e.hom = k := hk' _ ((Category.assoc m e.hom π).trans hm')
      rw [← w049095, Category.assoc, e.hom_inv_id, Category.comp_id]

end w947660
