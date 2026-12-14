import Mathlib
import R.M25534
import R.M73586
import R.M62918
import R.M65300
import R.M12810
import R.M91027
import R.M37445
import R.M42939
import R.M20838
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w421823 {α : Type*}
    [TopologicalSpace α] (s : Set α) :
    s ∈ irreducibleComponents α ↔
      IsIrreducible s ∧ ∀ t : Set α, IsIrreducible t → s ⊆ t → t ⊆ s :=
  ⟨fun h => ⟨h.1, fun _ ht hst => h.2 ht hst⟩, fun h => ⟨h.1, fun t ht hst => h.2 t ht hst⟩⟩

private theorem w941067 {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Topology.IsClosedEmbedding f) {S : Set β}
    (hr : Set.range f = S) (C : Set β) :
    (IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set β, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C)
      ↔ ∃ D ∈ irreducibleComponents α, f '' D = C := by
  constructor
  · rintro ⟨hirr, hsub, hmax⟩
    have w050874 : C ⊆ Set.range f := by rw [hr]; exact hsub
    have w102701 : f '' (f ⁻¹' C) = C := Set.image_preimage_eq_of_subset w050874
    refine ⟨f ⁻¹' C, (w421823 _).mpr ⟨?_, ?_⟩, w102701⟩
    · exact w459638 hf.toIsEmbedding hirr w050874
    · intro t ht w378312 x hx
      have w282149 : IsIrreducible (f '' t) := ht.image f hf.continuous.continuousOn
      have w039145 : C ⊆ f '' t := by
        rw [← w102701]
        exact Set.image_mono w378312
      have htS : f '' t ⊆ S := by
        rw [← hr]
        exact Set.image_subset_range _ _
      have heq : f '' t = C := hmax _ w282149 w039145 htS
      have hmem : f x ∈ C := by
        rw [← heq]
        exact ⟨x, hx, rfl⟩
      exact hmem
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨w020534, w643336⟩ := (w421823 _).mp hD
    refine ⟨w020534.image f hf.continuous.continuousOn, ?_, ?_⟩
    · rw [← hr]
      exact Set.image_subset_range _ _
    · intro C' hC' w117265 hS'
      have w245145 : C' ⊆ Set.range f := by rw [hr]; exact hS'
      have w820398 : IsIrreducible (f ⁻¹' C') :=
        w459638 hf.toIsEmbedding hC' w245145
      have w065424 : D ⊆ f ⁻¹' C' := fun x hx => w117265 ⟨x, hx, rfl⟩
      have h1 : f ⁻¹' C' ⊆ D := w643336 _ w820398 w065424
      have h2 : f '' (f ⁻¹' C') = C' := Set.image_preimage_eq_of_subset w245145
      apply Set.Subset.antisymm
      · rw [← h2]
        exact Set.image_mono h1
      · exact w117265

theorem w037704 {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ v932612 L J ↔
      ∃ D ∈ irreducibleComponents ↥(w265349 L J).subscheme,
        ⇑(w265349 L J).subschemeι '' D = C := by
  have w246726 : Topology.IsClosedEmbedding ⇑(w265349 L J).subschemeι :=
    Scheme.Hom.isClosedEmbedding (w265349 L J).subschemeι
  have hrange : Set.range ⇑(w265349 L J).subschemeι
      = (↑(w265349 L J).support : Set ↥Y) :=
    Scheme.IdealSheafData.range_subschemeι _
  exact w941067 w246726 hrange C

theorem w997532 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) (hC : C ∈ v932612 L J) : IsClosed C := by
  obtain ⟨D, hD, rfl⟩ := (w037704 L J C).mp hC
  exact (Scheme.Hom.isClosedEmbedding (w265349 L J).subschemeι).isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ hD)

theorem w267414 (T : w933046.{u}) (hT : T.v225906)
    (J : Finset (Fin T.boundary.length)) : (v932612 T.boundary J).Finite := by
  have := hT.v980632
  have : TopologicalSpace.NoetherianSpace ↥(w265349 T.boundary J).subscheme := inferInstance
  have h : v932612 T.boundary J =
      (fun D => ⇑(w265349 T.boundary J).subschemeι '' D) ''
        irreducibleComponents ↥(w265349 T.boundary J).subscheme := by
    ext C
    rw [w037704]
    exact Iff.rfl
  rw [h]
  exact Set.Finite.image _ (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ..)

private theorem w180047 (T : w933046.{u})
    (J : Finset (Fin T.boundary.length))
    (w387345 : AlgebraicGeometry.Smooth ((w265349 T.boundary J).subschemeι ≫ T.w011900)) :
    ∀ C₁ ∈ irreducibleComponents ↥(w265349 T.boundary J).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(w265349 T.boundary J).subscheme,
        (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
  have := w387345
  rintro C₁ h₁ C₂ h₂ ⟨x, hx₁, hx₂⟩
  exact w906479 _
    (fun z => w120702 ((w265349 T.boundary J).subschemeι ≫ T.w011900) z)
    h₁ h₂ hx₁ hx₂

theorem w591296 (T : w933046.{u})
    (J : Finset (Fin T.boundary.length))
    (w387345 : AlgebraicGeometry.Smooth ((w265349 T.boundary J).subschemeι ≫ T.w011900))
    (C C' : Set ↥T.scheme) (hC : C ∈ v932612 T.boundary J)
    (hC' : C' ∈ v932612 T.boundary J) (w713276 : C ≠ C') : Disjoint C C' := by
  obtain ⟨D, hD, rfl⟩ := (w037704 _ _ _).mp hC
  obtain ⟨D', hD', rfl⟩ := (w037704 _ _ _).mp hC'
  have hinj : Function.Injective ⇑(w265349 T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (w265349 T.boundary J).subschemeι).injective
  rw [Set.disjoint_left]
  rintro x ⟨d, hd, rfl⟩ ⟨d', hd', he⟩
  have w223204 : d' = d := hinj he
  subst w223204
  have w065424 : D = D' :=
    w180047 T J w387345 D hD D' hD' ⟨d', hd, hd'⟩
  exact w713276 (by rw [w065424])

theorem w347773 (T : w933046.{u}) (hT : T.v225906)
    (J : Finset (Fin T.boundary.length))
    (w387345 : AlgebraicGeometry.Smooth ((w265349 T.boundary J).subschemeι ≫ T.w011900))
    (𝒞 : Set (Set ↥T.scheme)) (h𝒞 : 𝒞 ⊆ v932612 T.boundary J) :
    IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞) := by
  have := hT.v980632
  have : TopologicalSpace.NoetherianSpace ↥(w265349 T.boundary J).subscheme := inferInstance
  have hinj : Function.Injective ⇑(w265349 T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (w265349 T.boundary J).subschemeι).injective
  have key : ⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 =
      ⋃₀ {D : Set ↥(w265349 T.boundary J).subscheme |
        D ∈ irreducibleComponents ↥(w265349 T.boundary J).subscheme ∧
          ⇑(w265349 T.boundary J).subschemeι '' D ∈ 𝒞} := by
    apply Set.Subset.antisymm
    · rintro x hx
      obtain ⟨C, w392572, hxC⟩ := hx
      obtain ⟨D, hD, rfl⟩ := (w037704 _ _ _).mp (h𝒞 w392572)
      obtain ⟨d, hd, hde⟩ := hxC
      have hdx : d = x := hinj hde
      subst hdx
      exact ⟨D, ⟨hD, w392572⟩, hd⟩
    · rintro x ⟨D, ⟨hD, w343030⟩, hxD⟩
      exact ⟨⇑(w265349 T.boundary J).subschemeι '' D, w343030, ⟨x, hxD, rfl⟩⟩
  rw [key]
  exact w902943
    (w180047 T J w387345) (fun D hD => hD.1)

theorem w534889 (T : w933046.{u}) (hT : T.v225906)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ v932612 T.boundary J)
    (w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (↑(w890471 T.boundary J 𝒞 w825371).support : Set ↥T.scheme) = ⋃₀ 𝒞 := by
  have := hT.v980632
  have : TopologicalSpace.NoetherianSpace ↥(w265349 T.boundary J).subscheme := inferInstance
  have hqc : QuasiCompact ((w278868 T.boundary J 𝒞 w825371).ι ≫
      (w265349 T.boundary J).subschemeι) := inferInstance
  have hsub : ⋃₀ 𝒞 ⊆ Set.range ⇑(w265349 T.boundary J).subschemeι := by
    rintro x ⟨C, hC, hxC⟩
    obtain ⟨D, hD, rfl⟩ := (w037704 _ _ _).mp (h𝒞 hC)
    obtain ⟨d, hd, rfl⟩ := hxC
    exact ⟨d, rfl⟩
  have h0 : ⇑((w278868 T.boundary J 𝒞 w825371).ι ≫ (w265349 T.boundary J).subschemeι)
      = ⇑(w265349 T.boundary J).subschemeι ∘ ⇑(w278868 T.boundary J 𝒞 w825371).ι := rfl
  have w367731 : Set.range ⇑(w278868 T.boundary J 𝒞 w825371).ι
      = ⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 :=
    Scheme.Opens.range_ι _
  have hrange : Set.range ⇑((w278868 T.boundary J 𝒞 w825371).ι ≫
      (w265349 T.boundary J).subschemeι) = ⋃₀ 𝒞 := by
    rw [h0, Set.range_comp, w367731]
    exact Set.image_preimage_eq_of_subset hsub
  have hfin : 𝒞.Finite := (w267414 T hT J).subset h𝒞
  have hclosed : IsClosed (⋃₀ 𝒞) := by
    rw [Set.sUnion_eq_biUnion]
    exact hfin.isClosed_biUnion
      (fun C hC => w997532 T.boundary J C (h𝒞 hC))
  have h1 : (↑(w890471 T.boundary J 𝒞 w825371).support : Set ↥T.scheme)
      = closure (Set.range ⇑((w278868 T.boundary J 𝒞 w825371).ι ≫
          (w265349 T.boundary J).subschemeι)) :=
    Scheme.Hom.support_ker _
  rw [h1, hrange]
  exact hclosed.closure_eq

end w947660

end
