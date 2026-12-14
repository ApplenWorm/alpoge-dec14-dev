import Mathlib

namespace w947660

open Set TopologicalSpace

theorem w622289 {X : Type*} [TopologicalSpace X]
    {T V : Set X} (hT : IsIrreducible T) (w344921 : IsClosed T) (hV : IsOpen V)
    (w536982 : V.Nonempty) (w778637 : V ⊆ T) : T ∈ irreducibleComponents X := by
  refine ⟨hT, ?_⟩
  intro S hS hTS
  show S ⊆ T
  intro s hs
  have w361248 : (S ∩ V).Nonempty := by
    obtain ⟨w, hw⟩ := w536982
    exact ⟨w, hTS (w778637 hw), hw⟩
  have w890153 : s ∈ closure V := by
    rw [mem_closure_iff]
    intro o ho hso
    obtain ⟨z, _, hz⟩ := hS.2 o V ho hV ⟨s, hs, hso⟩ w361248
    exact ⟨z, hz⟩
  have hsub : closure V ⊆ T := by
    rw [← w344921.closure_eq]
    exact closure_mono w778637
  exact hsub w890153

theorem w017429 {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsInducing f) {T : Set W}
    (hT : IsIrreducible T) (w351038 : T ⊆ Set.range f) : IsIrreducible (f ⁻¹' T) := by
  obtain ⟨t, ht⟩ := hT.nonempty
  obtain ⟨x0, hx0⟩ := w351038 ht
  subst hx0
  refine ⟨⟨x0, ht⟩, ?_⟩
  intro u v hu w573381 hu' hv'
  obtain ⟨U, hU, rfl⟩ := hf.isOpen_iff.mp hu
  obtain ⟨V, hV, rfl⟩ := hf.isOpen_iff.mp w573381
  obtain ⟨a, w350689, w158765⟩ := hu'
  obtain ⟨b, hb1, hb2⟩ := hv'
  obtain ⟨w, hw1, w503105⟩ := hT.2 U V hU hV ⟨f a, w350689, w158765⟩ ⟨f b, hb1, hb2⟩
  obtain ⟨y, rfl⟩ := w351038 hw1
  exact ⟨y, hw1, w503105⟩

theorem w220351 {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] {𝒜 : Set (Set X)} (h𝒜 : ∀ C ∈ 𝒜, C ∈ irreducibleComponents X) :
    IsClosed (⋃₀ 𝒜) := by
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents ..
  have hsub : 𝒜 ⊆ irreducibleComponents X := fun C hC => h𝒜 C hC
  rw [Set.sUnion_eq_biUnion]
  exact (hfin.subset hsub).isClosed_biUnion
    (fun C hC => isClosed_of_mem_irreducibleComponents _ (h𝒜 C hC))

theorem w902943 {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X]
    (hsep : ∀ C₁ ∈ irreducibleComponents X, ∀ C₂ ∈ irreducibleComponents X,
      (C₁ ∩ C₂).Nonempty → C₁ = C₂)
    {𝒜 : Set (Set X)} (h𝒜 : ∀ C ∈ 𝒜, C ∈ irreducibleComponents X) :
    IsOpen (⋃₀ 𝒜) := by
  have key : (⋃₀ 𝒜)ᶜ = ⋃₀ (irreducibleComponents X \ 𝒜) := by
    apply Set.Subset.antisymm
    · intro y hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents .., ?_⟩,
        mem_irreducibleComponent ..⟩
      intro hmem
      exact hy ⟨irreducibleComponent y, hmem, mem_irreducibleComponent ..⟩
    · intro y hyc
      obtain ⟨C, ⟨hC, hCA⟩, w567796⟩ := hyc
      show y ∉ ⋃₀ 𝒜
      intro hy
      obtain ⟨D, hD, w492350⟩ := hy
      have heq : C = D := hsep C hC D (h𝒜 D hD) ⟨y, w567796, w492350⟩
      rw [heq] at hCA
      exact hCA hD
  rw [← isClosed_compl_iff, key]
  exact w220351 (fun C hC => hC.1)

theorem w906479 (X : AlgebraicGeometry.Scheme)
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) {C₁ C₂ : Set X}
    (h₁ : C₁ ∈ irreducibleComponents X) (h₂ : C₂ ∈ irreducibleComponents X)
    {x : X} (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) : C₁ = C₂ := by
  have := hX x
  obtain ⟨ξ₁, hg₁⟩ := QuasiSober.sober h₁.1 (isClosed_of_mem_irreducibleComponents _ h₁)
  obtain ⟨ξ₂, hg₂⟩ := QuasiSober.sober h₂.1 (isClosed_of_mem_irreducibleComponents _ h₂)
  have w665027 : closure {ξ₁} = C₁ := hg₁
  have w865909 : closure {ξ₂} = C₂ := hg₂
  have hrange : Set.range (X.fromSpecStalk x).base = {y | y ⤳ x} :=
    AlgebraicGeometry.Scheme.range_fromSpecStalk ..
  have hm₁ : ξ₁ ∈ Set.range (X.fromSpecStalk x).base := by
    rw [hrange]
    exact specializes_iff_mem_closure.mpr (by rw [w665027]; exact hx₁)
  have hm₂ : ξ₂ ∈ Set.range (X.fromSpecStalk x).base := by
    rw [hrange]
    exact specializes_iff_mem_closure.mpr (by rw [w865909]; exact hx₂)
  have hcont : Continuous (X.fromSpecStalk x).base := (X.fromSpecStalk x).continuous
  have w104744 : IsIrreducible (Set.univ : Set (PrimeSpectrum (X.presheaf.stalk x))) :=
    IrreducibleSpace.isIrreducible_univ ..
  have w102701 : IsIrreducible (Set.range (X.fromSpecStalk x).base) := by
    rw [← Set.image_univ]
    exact w104744.image _ hcont.continuousOn
  have w005232 : IsIrreducible (closure (Set.range (X.fromSpecStalk x).base)) := w102701.closure
  have hs₁ : C₁ ⊆ closure (Set.range (X.fromSpecStalk x).base) := by
    rw [← w665027]
    exact closure_mono (Set.singleton_subset_iff.mpr hm₁)
  have hs₂ : C₂ ⊆ closure (Set.range (X.fromSpecStalk x).base) := by
    rw [← w865909]
    exact closure_mono (Set.singleton_subset_iff.mpr hm₂)
  have e₁ : closure (Set.range (X.fromSpecStalk x).base) ⊆ C₁ := h₁.2 w005232 hs₁
  have e₂ : closure (Set.range (X.fromSpecStalk x).base) ⊆ C₂ := h₂.2 w005232 hs₂
  exact Set.Subset.antisymm (hs₁.trans e₂) (hs₂.trans e₁)

theorem w973698 (X : AlgebraicGeometry.Scheme)
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) {C₁ C₂ : Set X}
    (h₁ : C₁ ∈ irreducibleComponents X) (h₂ : C₂ ∈ irreducibleComponents X)
    (w713276 : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact w713276 (w906479 X hX h₁ h₂ hx₁ hx₂)

end w947660
