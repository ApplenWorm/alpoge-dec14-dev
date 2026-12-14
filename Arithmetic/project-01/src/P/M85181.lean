module
public import P.M60722
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494
open CategoryTheory AlgebraicGeometry MonObj NumberField w681870 Dual

def w481522 {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : w864268 L} (𝒩 : w611878 A R) :
    Prop := Surjective 𝒩.hom ∧ ∀ n : ℕ, 0 < n → ∃ f : 𝒩.left ⟶ 𝒩.left, LocallyQuasiFinite f ∧ f ≫ 𝒩.hom = 𝒩.hom ∧
      𝒩.w630204 ≫ f = (𝟙 A.toOver ^ n).left ≫ 𝒩.w630204

def w419251 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K)
  (m : w219925 K A.v777681 A.dim) (𝒩 : w611878 A (𝓞 K)), m.v703907 →
  w481522 𝒩 ∨ IsProper 𝒩.hom → ∀ H, w249072 m (𝒩.w036980 (m.w876779 K A.v777681)) H ↔
    v133500 K A.v777681 fun L' K' _ _ _ _ _ => w249072 m (w170831 L' (𝓞 L') (m.w876779 L' K')) H

def w627834 (C : ℕ → ℕ → ℕ → ℕ) : Prop := w988404 C fun K _ _ A m H =>
  ∀ 𝒩 : w611878 A (𝓞 K), w481522 𝒩 ∨ IsProper 𝒩.hom →
    w249072 m (𝒩.w036980 (m.w876779 K A.v777681)) H

end w439130.w611278.w561494
