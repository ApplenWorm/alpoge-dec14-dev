import Mathlib
import R.M43716
import R.M66304

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w357036 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) : X₁.Opens :=
  (Z.comap π).support.compl

theorem w124817 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    w357036 π Z = (Z.comap π).support.compl := rfl

theorem w484713 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ((w357036 π Z : X₁.Opens) : Set X₁) = ((Z.comap π).support : Set X₁)ᶜ := rfl

theorem w771216 {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    (w138317 π Z D).comap (Scheme.Opens.ι (w357036 π Z)) =
      (D.comap π).comap (Scheme.Opens.ι (w357036 π Z)) := by
  have w670881 : QuasiCompact (Scheme.Opens.ι (w357036 π Z)) := inferInstance
  have w094685 : QuasiCompact
      (((D.comap π).comap (Scheme.Opens.ι (w357036 π Z))).subschemeι) := inferInstance
  have w423175 : QuasiCompact
      ((((D.comap π).comap (Scheme.Opens.ι (w357036 π Z))).subschemeι) ≫
        Scheme.Opens.ι (w357036 π Z)) := inferInstance
  have h1 : w138317 π Z D =
      ((((D.comap π).comap (Scheme.Opens.ι (w357036 π Z))).subschemeι) ≫
        Scheme.Opens.ι (w357036 π Z)).ker :=
    w603745 (D.comap π) (w357036 π Z)
  rw [h1]
  exact w255225
    ((D.comap π).comap (Scheme.Opens.ι (w357036 π Z)))
    (Scheme.Opens.ι (w357036 π Z))

theorem w828975 {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : Set.range ⇑g.base ⊆ ((w357036 π Z : X₁.Opens) : Set X₁)) :
    (w138317 π Z D).comap g = (D.comap π).comap g := by
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (w357036 π Z)).base := by
    rw [Scheme.Opens.range_ι]
    exact hg
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (w357036 π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    w771216]

theorem w710987 {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens) (hU : U ≤ w357036 π Z) :
    (w138317 π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine w828975 π Z D (Scheme.Opens.ι U) ?_
  rw [Scheme.Opens.range_ι]
  exact hU

theorem w317903 {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens)
    (hU : Disjoint (U : Set X₁) (((Z.comap π).support : Set X₁))) :
    (w138317 π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine w710987 π Z D U ?_
  intro x hx
  have hx' : x ∉ ((Z.comap π).support : Set X₁) := Set.disjoint_left.mp hU hx
  exact hx'

theorem w709069 {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : (Z.comap π).comap g = ⊤) :
    (w138317 π Z D).comap g = (D.comap π).comap g := by
  have hsupp : ((((Z.comap π).comap g).support : Closeds B) : Set B)
      = ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hempty : ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) = ∅ := by
    rw [← hsupp, hg]
    simp
  have hbase : ∀ b : B, ⇑g.base b ∈ ((w357036 π Z : X₁.Opens) : Set X₁) := by
    intro b
    rw [w484713]
    simp only [Set.mem_compl_iff]
    intro hmem
    have hb : b ∈ ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := hmem
    rw [hempty] at hb
    simp at hb
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (w357036 π Z)).base := by
    rintro x ⟨b, rfl⟩
    have h0 : ⇑g.base b ∈ ((w357036 π Z : X₁.Opens) : Set X₁) := hbase b
    simpa [Scheme.Opens.range_ι] using h0
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (w357036 π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    w771216]

end w947660
