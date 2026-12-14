import Mathlib
import R.M94334
import R.M47406
import R.M43716
import R.M66304
import R.M78761
import R.M83154
import R.M97060
import R.M17658
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w294544 {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (e : A ⟶ B)
    (h : e ≫ g = f) : g.ker ≤ f.ker := by
  subst h
  exact Scheme.Hom.le_ker_comp e g

theorem w042346 {X X₁ X₁' : Scheme.{u}} (π : X₁ ⟶ X)
    (f : X₁' ≅ X₁) (Z D : X.IdealSheafData) (w966226 : w700544 (Z.comap π))
    [QuasiCompact (w547425 π Z D)]
    [QuasiCompact (w547425 (f.hom ≫ π) Z D)] :
    (w138317 π Z D).comap f.hom = w138317 (f.hom ≫ π) Z D := by
  have w596486 : w138317 (f.hom ≫ π) Z D
      = w138317 f.hom (Z.comap π) (D.comap π) :=
    w202412 (f.hom ≫ π) f.hom Z D (Z.comap π) (D.comap π)
      (by rw [Scheme.IdealSheafData.comap_comp])
      (by rw [Scheme.IdealSheafData.comap_comp])
  obtain ⟨m₀, hiso, hm₀⟩ :=
    Scheme.IdealSheafData.w283845 f.hom (D.comap π)
  have := hiso
  have hsupp : ((Z.comap π).comap f.hom).support.compl
      = f.hom ⁻¹ᵁ (Z.comap π).support.compl := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have h1 : m₀ ⁻¹ᵁ w745854 π Z D
      = ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ (f.hom ⁻¹ᵁ (Z.comap π).support.compl) :=
    congrArg (fun w => w ⁻¹ᵁ (Z.comap π).support.compl) hm₀
  have hV' : w745854 f.hom (Z.comap π) (D.comap π)
      = m₀ ⁻¹ᵁ w745854 π Z D := by
    rw [h1]
    exact congrArg (fun W => ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ W) hsupp
  have w298948 : m₀ ≫ ((D.comap π).subschemeι ≫ inv f.hom)
      = ((D.comap π).comap f.hom).subschemeι := by
    rw [← Category.assoc, hm₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have w574084 : inv m₀ ≫ ((D.comap π).comap f.hom).subschemeι
      = (D.comap π).subschemeι ≫ inv f.hom := by
    rw [IsIso.inv_comp_eq, w298948]
  have w736182 : w745854 π Z D
      ≤ inv m₀ ⁻¹ᵁ w745854 f.hom (Z.comap π) (D.comap π) := by
    rw [hV']
    have h3 : inv m₀ ⁻¹ᵁ (m₀ ⁻¹ᵁ w745854 π Z D)
        = (inv m₀ ≫ m₀) ⁻¹ᵁ w745854 π Z D := rfl
    rw [h3, IsIso.inv_hom_id]
    simp
  have w659182 : (Scheme.Hom.resLE m₀ (w745854 π Z D)
        (w745854 f.hom (Z.comap π) (D.comap π)) (le_of_eq hV'))
      ≫ (w547425 π Z D ≫ inv f.hom)
      = w547425 f.hom (Z.comap π) (D.comap π) := by
    rw [w101388 π Z D,
      w101388 f.hom (Z.comap π) (D.comap π),
      ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Category.assoc, w298948]
  have w196808 : (Scheme.Hom.resLE (inv m₀)
        (w745854 f.hom (Z.comap π) (D.comap π))
        (w745854 π Z D) w736182)
      ≫ w547425 f.hom (Z.comap π) (D.comap π)
      = w547425 π Z D ≫ inv f.hom := by
    rw [w101388 f.hom (Z.comap π) (D.comap π),
      w101388 π Z D, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
      Category.assoc, w574084, Category.assoc]
  have hcomp : (w547425 π Z D ≫ inv f.hom) ≫ f.hom
      = w547425 π Z D := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have : QuasiCompact (w547425 π Z D ≫ inv f.hom) := inferInstance
  have : QuasiCompact ((w547425 π Z D ≫ inv f.hom) ≫ f.hom) := by
    rw [hcomp]
    infer_instance
  have hL := w375493
    (w547425 π Z D ≫ inv f.hom) f.hom
  rw [hcomp] at hL
  rw [w596486, w583473 π Z D, hL,
    w583473 f.hom (Z.comap π) (D.comap π)]
  exact le_antisymm (w294544 _ _ _ w659182) (w294544 _ _ _ w196808)

theorem w827252 {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (w441061 : Scheme.Hom.ker ι₁ = w138317 π Z (Scheme.Hom.ker ι)) :
    ∃ (e : S ≅ (Scheme.Hom.ker ι).subscheme)
      (e₁ : S₁ ≅ (w138317 π Z (Scheme.Hom.ker ι)).subscheme),
      e.hom ≫ (Scheme.Hom.ker ι).subschemeι = ι ∧
        e₁.hom ≫ (w138317 π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ ∧
        e₁.hom ≫ w326370 π Z (Scheme.Hom.ker ι) = ρ ≫ e.hom := by
  have w121855 : (Scheme.Hom.ker ι).subschemeι.ker = Scheme.Hom.ker ι :=
    Scheme.IdealSheafData.ker_subschemeι _
  have w602379 : (w138317 π Z (Scheme.Hom.ker ι)).subschemeι.ker
      = w138317 π Z (Scheme.Hom.ker ι) :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hu : IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq w121855) ≫
      (Scheme.Hom.ker ι).subschemeι = ι := IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq w121855)) :=
    IsClosedImmersion.isIso_of_ker_eq ι (Scheme.Hom.ker ι).subschemeι _ hu w121855.symm
  have hu₁ : IsClosedImmersion.lift (w138317 π Z (Scheme.Hom.ker ι)).subschemeι ι₁
        (le_of_eq (w602379.trans w441061.symm)) ≫
      (w138317 π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (w138317 π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (w602379.trans w441061.symm))) :=
    IsClosedImmersion.isIso_of_ker_eq ι₁ (w138317 π Z (Scheme.Hom.ker ι)).subschemeι _
      hu₁ (w441061.trans w602379.symm)
  refine ⟨asIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq w121855)),
    asIso (IsClosedImmersion.lift (w138317 π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (w602379.trans w441061.symm))), hu, hu₁, ?_⟩
  rw [← cancel_mono (Scheme.Hom.ker ι).subschemeι, Category.assoc,
    w520669 π Z (Scheme.Hom.ker ι), ← Category.assoc]
  simp only [asIso_hom]
  rw [hu₁, Category.assoc, hu, hsq]

theorem w369142 {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (w441061 : Scheme.Hom.ker ι₁ = w138317 π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (w937731 : w537593 p Z (Scheme.Hom.ker ι :: E))
    (w523757 : Scheme.Hom.ker ι ≤ Z) (hπ : w718279 π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (w138317 π Z D).comap ι₁ =
      w138317 ρ (Z.comap ι) (D.comap ι) := by
  obtain ⟨e, e₁, he, he₁, hcomm⟩ :=
    w827252 π Z ι ι₁ ρ hsq w441061
  have : IsLocallyNoetherian (w138317 π Z (Scheme.Hom.ker ι)).subscheme :=
    w682194 _
  have hq := w589743 π Z (Scheme.Hom.ker ι) hπ
  have w471838 : (e₁.hom ≫ w326370 π Z (Scheme.Hom.ker ι)) ≫
      (Scheme.Hom.ker ι).subschemeι = ρ ≫ ι := by
    rw [Category.assoc, w520669, ← Category.assoc, he₁, hsq]
  have w137697 := w392459 p π Z (Scheme.Hom.ker ι) E w937731 w523757 hπ D hD
  have h1 : (w138317 π Z D).comap ι₁
      = ((w138317 π Z D).comap
          (w138317 π Z (Scheme.Hom.ker ι)).subschemeι).comap e₁.hom := by
    rw [← he₁, Scheme.IdealSheafData.comap_comp]
  rw [h1, w137697, w042346
    (w326370 π Z (Scheme.Hom.ker ι)) e₁ (Z.comap (Scheme.Hom.ker ι).subschemeι)
    (D.comap (Scheme.Hom.ker ι).subschemeι) hq.1]
  refine w202412 _ ρ _ _ _ _ ?_ ?_
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, w471838]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, w471838]

theorem w156525 {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S) (hsq : ι₁ ≫ π = ρ ≫ ι)
    (Z : X.IdealSheafData) :
    (w642662 π Z).comap ι₁ = w642662 ρ (Z.comap ι) := by
  rw [w319826, w319826, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem w340046 {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (w441061 : Scheme.Hom.ker ι₁ = w138317 π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (w937731 : w537593 p Z (Scheme.Hom.ker ι :: E))
    (w523757 : Scheme.Hom.ker ι ≤ Z) (hπ : w718279 π Z) :
    (List.map (w138317 π Z) E ++ [w642662 π Z]).map
        (fun A => A.comap ι₁) =
      List.map (w138317 ρ (Z.comap ι)) (List.map (fun D => D.comap ι) E) ++
        [w642662 ρ (Z.comap ι)] := by
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.map_congr_left ?_
    intro D hD
    exact w369142 p π Z ι ι₁ ρ hsq w441061 E w937731 w523757 hπ D hD
  · rw [w156525 π ι ι₁ ρ hsq Z]

end w947660

end
