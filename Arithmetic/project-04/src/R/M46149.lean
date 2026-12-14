import Mathlib
import R.M04974
import R.M18840

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

variable {α : Type*} [TopologicalSpace α]

private theorem w426473 {R S : Type*} [CommRing R] [CommRing S] [_root_.IsReduced S]
    (φ : R →+* S) : (RingHom.ker φ).radical = RingHom.ker φ := by
  refine le_antisymm ?_ Ideal.le_radical
  rintro x ⟨n, hn⟩
  rw [RingHom.mem_ker] at hn ⊢
  have hx : φ x ^ n = 0 := by rw [← map_pow]; exact hn
  exact IsNilpotent.eq_zero ⟨n, hx⟩

theorem w501157 [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    IsClosed (⋃₀ S) := by
  have hfin : S.Finite :=
    Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents) hS
  rw [Set.sUnion_eq_biUnion]
  refine hfin.isClosed_biUnion ?_
  intro s hs
  apply isClosed_of_mem_irreducibleComponents
  exact hS hs

theorem w244085 [NoetherianSpace α]
    (S : Set (Set α)) :
    IsOpen ((⋃₀ (irreducibleComponents α \ S))ᶜ) :=
  (w501157 Set.sdiff_subset).isOpen_compl

theorem w711945 (S : Set (Set α)) :
    (⋃₀ (irreducibleComponents α \ S))ᶜ ⊆ ⋃₀ S := by
  intro x hx
  rw [Set.mem_compl_iff] at hx
  have hmem : x ∈ irreducibleComponent x := by apply mem_irreducibleComponent
  have hcomp : irreducibleComponent x ∈ irreducibleComponents α := by
    apply irreducibleComponent_mem_irreducibleComponents
  by_cases hC : irreducibleComponent x ∈ S
  · exact ⟨irreducibleComponent x, hC, hmem⟩
  · exact (hx ⟨irreducibleComponent x, ⟨hcomp, hC⟩, hmem⟩).elim

theorem w848373 [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    closure ((⋃₀ (irreducibleComponents α \ S))ᶜ) = ⋃₀ S := by
  have w407894 : IsClosed (⋃₀ (irreducibleComponents α \ S)) :=
    w501157 Set.sdiff_subset
  apply Set.Subset.antisymm
  · exact closure_minimal (w711945 S)
      (w501157 hS)
  · rintro x ⟨C, hCS, hxC⟩
    have w968920 : C ∈ irreducibleComponents α := hS hCS
    have w714616 : IsIrreducible C := w968920.1
    have hnot : ¬ C ⊆ ⋃₀ (irreducibleComponents α \ S) := by
      intro hsub
      have hfin : (irreducibleComponents α \ S).Finite :=
        Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents)
          Set.sdiff_subset
      obtain ⟨D, hD, hCD⟩ := isIrreducible_iff_sUnion_isClosed.mp w714616 hfin.toFinset
        (fun z hz => isClosed_of_mem_irreducibleComponents z (hfin.mem_toFinset.mp hz).1)
        (by rwa [hfin.coe_toFinset])
      have hD' : D ∈ irreducibleComponents α \ S := hfin.mem_toFinset.mp hD
      have w134881 : D ⊆ C := w968920.2 hD'.1.1 hCD
      exact hD'.2 (by rw [Set.Subset.antisymm w134881 hCD]; exact hCS)
    obtain ⟨y, w567796, w687878⟩ := Set.not_subset.mp hnot
    rw [mem_closure_iff]
    intro o ho hxo
    obtain ⟨z, hz, w884877, w023101⟩ := w714616.2 o (⋃₀ (irreducibleComponents α \ S))ᶜ ho
      w407894.isOpen_compl ⟨x, hxC, hxo⟩ ⟨y, w567796, w687878⟩
    exact ⟨z, w884877, w023101⟩

theorem w200764 {X : Scheme.{u}} {Z₁ Z₂ : Closeds ↥X}
    (h : (Z₁ : Set ↥X) = (Z₂ : Set ↥X)) :
    Scheme.IdealSheafData.vanishingIdeal Z₁ = Scheme.IdealSheafData.vanishingIdeal Z₂ := by
  have w512847 : Z₁ = Z₂ := SetLike.coe_injective h
  rw [w512847]

def w413922 (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) : X.Opens :=
  ⟨(⋃₀ (irreducibleComponents ↥X \ S))ᶜ,
    w244085 S⟩

@[simp]
theorem w545936 (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) :
    (w413922 X S : Set ↥X) = (⋃₀ (irreducibleComponents ↥X \ S))ᶜ :=
  rfl

private theorem w160403 {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] :
    (Scheme.Hom.ker g).radical = Scheme.Hom.ker g := by
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_radical _)
  show (Scheme.Hom.ker g).radical ≤
    Scheme.IdealSheafData.ofIdeals fun U => RingHom.ker (CommRingCat.Hom.hom (g.app U.1))
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U
  have := AlgebraicGeometry.IsReduced.component_reduced (X := X) (g ⁻¹ᵁ U.1)
  have hle : (Scheme.Hom.ker g).ideal U ≤ RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := by
    unfold AlgebraicGeometry.Scheme.Hom.ker
    exact Scheme.IdealSheafData.ideal_ofIdeals_le _ U
  rw [Scheme.IdealSheafData.radical_ideal]
  calc ((Scheme.Hom.ker g).ideal U).radical
      ≤ (RingHom.ker (CommRingCat.Hom.hom (g.app U.1))).radical := Ideal.radical_mono hle
    _ = RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := w426473 _

private theorem w506831 {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] {Z : Closeds ↥Y}
    (w512847 : ((Scheme.Hom.ker g).support : Set ↥Y) = (Z : Set ↥Y)) :
    Scheme.Hom.ker g = Scheme.IdealSheafData.vanishingIdeal Z := by
  rw [← w200764 w512847, Scheme.IdealSheafData.vanishingIdeal_support,
    w160403 g]

theorem w984104 {X X' : Scheme.{u}} (f : X' ⟶ X)
    [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced X']
    [NoetherianSpace ↥X] [NoetherianSpace ↥X'] [AlgebraicGeometry.Flat f]
    {S : Set (Set ↥X)} (hS : S ⊆ irreducibleComponents ↥X)
    {Z : Closeds ↥X} (w512847 : (Z : Set ↥X) = ⋃₀ S)
    {Z' : Closeds ↥X'} (hZ' : (Z' : Set ↥X') = f.base ⁻¹' (⋃₀ S)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap f =
      Scheme.IdealSheafData.vanishingIdeal Z' := by
  have w094685 : QuasiCompact (w413922 X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have w423175 : QuasiCompact (f ⁻¹ᵁ w413922 X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have w846610 : closure ((w413922 X S : X.Opens) : Set ↥X) = (Z : Set ↥X) := by
    rw [w545936, w512847]
    exact w848373 hS
  have h1 : (w413922 X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z := by
    apply w506831
    rw [Scheme.Hom.support_ker, ← w846610]
    congr 1
    exact Scheme.Opens.range_ι _
  have w569823 :
      closure ((f ⁻¹ᵁ w413922 X S : X'.Opens) : Set ↥X') = (Z' : Set ↥X') := by
    have w005232 : IsClosed (⇑f.base ⁻¹' (⋃₀ S)) := by
      rw [← hZ']; exact Z'.2
    rw [hZ']
    show closure (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ))
        = ⇑f.base ⁻¹' (⋃₀ S)
    apply Set.Subset.antisymm
    · exact closure_minimal
        (Set.preimage_mono (w711945 S)) w005232
    · intro x' hx'
      have hx'' : f.base x' ∈ ⋃₀ S := hx'
      obtain ⟨C, hCS, hfx⟩ := hx''
      have w968920 : C ∈ irreducibleComponents ↥X := hS hCS
      obtain ⟨η, hη⟩ :=
        QuasiSober.sober w968920.1 (isClosed_of_mem_irreducibleComponents C w968920)
      have w250953 : η ∈ (⋃₀ (irreducibleComponents ↥X \ S))ᶜ := by
        rintro ⟨D, ⟨w012842, w868476⟩, w282593⟩
        have hCD : C ⊆ D := by
          rw [← hη]
          exact (isClosed_of_mem_irreducibleComponents D w012842).closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr w282593)
        have w134881 : D ⊆ C := w968920.2 w012842.1 hCD
        exact w868476 (Set.Subset.antisymm hCD w134881 ▸ hCS)
      have hspec : η ⤳ f.base x' := by
        rw [specializes_iff_mem_closure, hη]
        exact hfx
      obtain ⟨y', w909441, w900429⟩ := AlgebraicGeometry.Flat.generalizingMap f hspec
      have w820738 : f.base y' ∈ ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ) := by
        rw [w900429]; exact w250953
      have w431599 : y' ∈ (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ)) := w820738
      exact closure_mono (Set.singleton_subset_iff.mpr w431599)
        (specializes_iff_mem_closure.mp w909441)
  have h2 : (f ⁻¹ᵁ w413922 X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z' := by
    apply w506831
    rw [Scheme.Hom.support_ker, ← w569823]
    congr 1
    exact Scheme.Opens.range_ι _
  have hpb := isPullback_morphismRestrict f (w413922 X S)
  have h4 := w900051 hpb
  rw [← h1, ← h2, h4]

end w947660
