import P.M11475

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField w681870

namespace w806029

theorem w460854 {R : CommRingCat} {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    (q₁ q₂ : Spec R ⟶ Y) (i₁ : ⊤ ≤ q₁ ⁻¹ᵁ U) (i₂ : ⊤ ≤ q₂ ⁻¹ᵁ U)
    (h : q₁.appLE U ⊤ i₁ = q₂.appLE U ⊤ i₂) : q₁ = q₂ := by
  have e₁ := IsAffineOpen.SpecMap_appLE_fromSpec q₁ hU (isAffineOpen_top _) i₁
  have e₂ := IsAffineOpen.SpecMap_appLE_fromSpec q₂ hU (isAffineOpen_top _) i₂
  rw [h, e₂, IsAffineOpen.fromSpec_top] at e₁
  exact ((cancel_epi _).mp e₁).symm

theorem w479955 {R S : CommRingCat} (f : R ⟶ S) (e : ⊤ ≤ Spec.map f ⁻¹ᵁ ⊤) :
    (Spec.map f).appLE ⊤ ⊤ e ≫ (Scheme.ΓSpecIso S).hom = (Scheme.ΓSpecIso R).hom ≫ f := by
  rw [← Scheme.ΓSpecIso_naturality]
  congr 1

theorem v930255 {K : Type} [Field K] {Y : Scheme} (q : Spec (.of K) ⟶ Y) (U : Y.Opens)
    (h : ∀ y, q y ∈ U) : ⊤ ≤ q ⁻¹ᵁ U := fun y _ => h y

theorem v343273 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (hf : f.FiniteType) : ∃ t : Set B, t.Finite ∧ ∀ u v : B →+* C,
      (∀ c, u (f c) = v (f c)) → (∀ y ∈ t, u y = v y) → u = v := by
  let _ := f.toAlgebra
  obtain ⟨s, hs⟩ := (hf : Algebra.FiniteType A B).out
  refine ⟨s, s.finite_toSet, fun u v hc ht => ?_⟩
  ext y
  have hy : y ∈ Algebra.adjoin A (s : Set B) := by rw [hs]; trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ht x hx
  | algebraMap r => exact hc r
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem w480613 {Y Z : Scheme} {r₁ r₂ : Y ⟶ Z} (h : r₁ = r₂) (U : Z.Opens) (V : Y.Opens)
    (e₁ : V ≤ r₁ ⁻¹ᵁ U) (e₂ : V ≤ r₂ ⁻¹ᵁ U) : r₁.appLE U V e₁ = r₂.appLE U V e₂ := by
  subst h; rfl

end w806029

theorem w184532 : w806029 := by
  intro k Ω _ _ _ X P hX
  obtain ⟨y₀⟩ : Nonempty (Spec (CommRingCat.of Ω)) := inferInstance
  have hsub : ∀ y : Spec (CommRingCat.of Ω), y = y₀ := fun y =>
    Subsingleton.elim (α := PrimeSpectrum Ω) y y₀
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (P.left y₀))
  have hp : ∀ y, P.left y ∈ U := fun y => hsub y ▸ hxU
  let q : (Ω →+* Ω) → (Spec (CommRingCat.of Ω) ⟶ X.left) := fun a =>
    Spec.map (CommRingCat.ofHom a) ≫ P.left
  have hq : ∀ a y, q a y ∈ U := fun a y => by
    simpa [q, Scheme.Hom.comp_apply] using hp _
  let φ : Γ(X.left, U) ⟶ CommRingCat.of Ω :=
    P.left.appLE U ⊤ (w806029.v930255 _ _ hp) ≫ (Scheme.ΓSpecIso _).hom
  have hΦ : ∀ a : Ω →+* Ω,
      (q a).appLE U ⊤ (w806029.v930255 _ _ (hq a)) ≫ (Scheme.ΓSpecIso _).hom =
      φ ≫ CommRingCat.ofHom a := fun a => by
    have e : ⊤ ≤ Spec.map (CommRingCat.ofHom a) ⁻¹ᵁ ⊤ := by simp
    have h1 := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom a)) P.left U ⊤ ⊤
      (w806029.v930255 _ _ hp) e
    have h2 := w806029.w479955 (CommRingCat.ofHom a) e
    rw [← h1, Category.assoc, h2]
    rfl
  have j : U ≤ X.hom ⁻¹ᵁ ⊤ := by simp
  have hk : X.hom.appLE ⊤ U j ≫ φ =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (algebraMap k Ω) := by
    have e : ⊤ ≤ Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ⁻¹ᵁ ⊤ := by simp
    have h1 := Scheme.Hom.appLE_comp_appLE P.left X.hom ⊤ U ⊤ j (w806029.v930255 _ _ hp)
    have e' : ⊤ ≤ (P.left ≫ X.hom) ⁻¹ᵁ ⊤ := by simp
    have h3 := w806029.w480613 (Over.w P) ⊤ ⊤ e' e
    simp only [φ]
    rw [← Category.assoc, h1, h3]
    exact w806029.w479955 _ e
  obtain ⟨t, ht, huv⟩ :=
    w806029.v343273 (C := Ω) _ (hX.finiteType_appLE (isAffineOpen_top _) hU j)
  refine ⟨φ.hom '' t, ht.image _, fun σ τ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hl : q σ = q τ := congrArg CommaMorphism.left h
    have h4 := w806029.w480613 hl U ⊤ (w806029.v930255 _ _ (hq σ))
      (w806029.v930255 _ _ (hq τ))
    rw [← cancel_mono (Scheme.ΓSpecIso _).hom, hΦ, hΦ] at h4
    rintro _ ⟨y, -, rfl⟩
    exact congrArg (fun w => w.hom y) h4
  · apply Over.OverMorphism.ext
    refine w806029.w460854 hU (q σ) (q τ) (w806029.v930255 _ _ (hq σ))
      (w806029.v930255 _ _ (hq τ)) ?_
    rw [← cancel_mono (Scheme.ΓSpecIso _).hom, hΦ, hΦ]
    ext1
    refine huv _ _ (fun c => ?_) (fun y hy => h _ ⟨y, hy, rfl⟩)
    have h5 := congrArg (fun w => w.hom c) hk
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h5 ⊢
    rw [h5]
    simp

end w439130.w611278.w732448
