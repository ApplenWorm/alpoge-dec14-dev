import P.M36279

noncomputable section
namespace w439130.w611278.w561494.w911207
open CategoryTheory AlgebraicGeometry MvPolynomial w595962

def w815939 {O ι : Type} [CommRing O] {f : MvPolynomial ι O} (M : w405970 (Ideal.span {f})) : Prop :=
  ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, w115927 M Q e y) ∧
    ∀ e y, w115927 M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', w115927 M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)

def v819083 : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : w405970 (Ideal.span {f})),
  f.IsHomogeneous d₀ → w815939 M

def v006515 : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : w405970 (Ideal.span {f})),
  f.IsHomogeneous d₀ → w815939 M → ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O),
    IsReduced M.space.left → (∀ α i, (p α i).IsHomogeneous (d α)) →
    (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, w115927 M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → w115927 M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

theorem w708520 (hP : v819083) (hM : v006515) : w911207 := fun O ι _ f d₀ M hf =>
  ⟨hP O ι f d₀ M hf, hM O ι f d₀ M hf (hP O ι f d₀ M hf)⟩

end w439130.w611278.w561494.w911207
