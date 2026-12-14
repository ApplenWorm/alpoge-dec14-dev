import P.M15293

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace w439130.w772194.w631018

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem w742584 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : w947660.w718279 π J)
    {A A' : Subalgebra k K} (w188998 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (w513829 : w140899 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w188998).toRingHom) ≫ ι)
    {W : X'.Opens} (w752705 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : w101614 π ι am l W hW) :
    ∃ ρ : Spec Γ(X', W) ⟶ Spec (CommRingCat.of A'), ρ ≫ ι' = w752705.fromSpec := by
  classical
  set θ : A →+* Γ(X', W) := (w837537 π ι W hW).hom with w606571
  obtain ⟨hnz, w157548⟩ := hC
  have hmem : ∀ m, u m * (am l : K) ∈ A := fun m => by rw [hua m]; exact (am m).2
  have hs : ∀ m, ∃ s : Γ(X', W), θ (am m) = θ (am l) * s := fun m => w157548 m
  choose s hs using hs
  obtain ⟨ψ, hψ⟩ := w743689 w188998 u hu (am l) (by exact_mod_cast ha) hmem hgen θ
    hnz s (fun m => by
      have : (⟨u m * (am l : K), hmem m⟩ : A) = am m := Subtype.ext (hua m)
      rw [this, hs m, mul_comm])
  refine ⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩
  have hg : w947660.w700544 (J.comap (w752705.fromSpec ≫ π)) := by
    rw [← w689319 π ι W w752705 hW]
    refine w592424 J _ (θ (am l)) hnz ?_
    rw [show w837537 π ι W hW = CommRingCat.ofHom θ from rfl, w977272, w513829,
      Ideal.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      exact Ideal.mem_span_singleton.mpr (w157548 m)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨l, rfl⟩
  refine w033127 hπ hg ?_ rfl
  rw [Category.assoc, hι', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  exact w689319 π ι W w752705 hW

theorem w862163 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : w947660.w718279 π J)
    {A A' : Subalgebra k K} (w188998 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (w513829 : w140899 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w188998).toRingHom) ≫ ι)
    {W : X'.Opens} (w752705 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : w101614 π ι am l W hW) {x' : X'} (hx : x' ∈ W) : ∃ q, ι'.base q = x' := by
  obtain ⟨ρ, hρ⟩ := w742584 hπ w188998 w513829 u hu l hua hgen ha hι' w752705 hW hC
  have hx' : x' ∈ Set.range w752705.fromSpec.base := by rw [w752705.range_fromSpec]; exact hx
  obtain ⟨y, rfl⟩ := hx'
  exact ⟨ρ.base y, by rw [← hρ]; rfl⟩

end w439130.w772194.w631018
