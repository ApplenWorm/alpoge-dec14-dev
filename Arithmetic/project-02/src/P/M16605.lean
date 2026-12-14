import P.M10715

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial w387988.w430892 Limits

noncomputable section

namespace w140342

variable {K : w186652} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : w167906 K}
  {T : w424533 ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.w300491 R ≃+ Additive (Over.mk (w756521 (algebraMap K R)) ⟶ G.X)}
  {o : Fin (r + 1)} (ho : T.w449565 o) (hψ : w818322 T ψ)

include hψ in
theorem w039819 : Mono (w757807 ψ ho) :=
  ⟨fun {Z} g₁ g₂ h => Z.affineCover.hom_ext g₁ g₂ fun _ =>
    w447204 ho hψ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (Z.affineCover.f _ ≫ ·) h).trans (Category.assoc _ _ _).symm))⟩

theorem w498098 : ⊤ ≤ w757807 ψ ho ⁻¹ᵁ w854628 hψ o :=
  (w993935 hψ (w075884 ho) o).2 ⟨_, w285970 ho⟩

theorem v768555 {A : CommRingCat} (f : Spec A ⟶ G.X.left) (hf : ⊤ ≤ f ⁻¹ᵁ w854628 hψ o) :
    ∃ g : Spec A ⟶ Spec (.of (w837537 ρ o)), g ≫ w757807 ψ ho = f := by
  letI := w572373 f
  have hP := w473900 (ψ := ψ) f (w069162 f)
  obtain ⟨y, hy⟩ := (w993935 hψ (w452128 (ψ := ψ) f (w069162 f)) o).1 (by rw [hP]; exact hf)
  exact ⟨_, (w273281 ho hψ hy).symm.trans hP⟩

theorem w392390 {Y : Scheme} (f : Y ⟶ (w854628 hψ o).toScheme) :
    ⊤ ≤ (f ≫ (w854628 hψ o).ι) ⁻¹ᵁ w854628 hψ o := by
  rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
  exact le_rfl

def w158430 {A : CommRingCat} (f : Spec A ⟶ (w854628 hψ o).toScheme) : Spec A ⟶ Spec (.of (w837537 ρ o)) :=
  (v768555 ho hψ (f ≫ (w854628 hψ o).ι) (w392390 hψ f)).choose

theorem w645491 {A : CommRingCat} (f : Spec A ⟶ (w854628 hψ o).toScheme) :
    w158430 ho hψ f ≫ w757807 ψ ho = f ≫ (w854628 hψ o).ι :=
  (v768555 ho hψ (f ≫ (w854628 hψ o).ι) (w392390 hψ f)).choose_spec

def w217686 : (w854628 hψ o).toScheme ⟶ Spec (.of (w837537 ρ o)) :=
  (w854628 hψ o).toScheme.affineCover.glueMorphisms 
    (fun i => w158430 ho hψ ((w854628 hψ o).toScheme.affineCover.f i)) fun i k => by
    haveI := w039819 ho hψ
    refine (cancel_mono (w757807 ψ ho)).1 ((Category.assoc _ _ _).trans ?_)
    refine ((congrArg (pullback.fst _ _ ≫ ·) (w645491 ho hψ _)).trans ?_).trans (Category.assoc _ _ _).symm
    refine (pullback.condition_assoc _).trans ?_
    exact (congrArg (pullback.snd _ _ ≫ ·) (w645491 ho hψ _)).symm

theorem w659351 : w217686 ho hψ ≫ w757807 ψ ho = (w854628 hψ o).ι :=
  Scheme.Cover.hom_ext (w854628 hψ o).toScheme.affineCover _ _ fun i =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w757807 ψ ho) (Scheme.Cover.ι_glueMorphisms _ _ _ i)).trans
      (w645491 ho hψ _))

theorem w876698 : Set.range (w757807 ψ ho) ⊆ Set.range (w854628 hψ o).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨b, rfl⟩
  exact w498098 ho hψ (show b ∈ ⊤ from trivial)

include ho in
theorem w030869 : IsAffineOpen (w854628 hψ o) := by
  haveI := w039819 ho hψ
  let u := IsOpenImmersion.lift (w854628 hψ o).ι (w757807 ψ ho) (w876698 ho hψ)
  have hu : u ≫ (w854628 hψ o).ι = w757807 ψ ho := IsOpenImmersion.lift_fac _ _ _
  have h₁ : w217686 ho hψ ≫ u = 𝟙 _ := by
    rw [← cancel_mono (w854628 hψ o).ι, Category.assoc, hu, w659351, Category.id_comp]
  have h₂ : u ≫ w217686 ho hψ = 𝟙 _ := by
    rw [← cancel_mono (w757807 ψ ho), Category.assoc, w659351, hu, Category.id_comp]
  haveI : IsIso (w217686 ho hψ) := ⟨⟨u, h₁, h₂⟩⟩
  exact IsAffine.of_isIso (w217686 ho hψ)

end w140342

end

end w630365.w167906
