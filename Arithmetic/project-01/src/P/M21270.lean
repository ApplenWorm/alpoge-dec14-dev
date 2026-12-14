import P.M16593
import P.M43720

set_option autoImplicit false
noncomputable section
namespace w872523
open w630365 CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev w599178 (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R

section
variable {F : Type} [Field F] (i : F →+* v864631) (G H : Grp (Over (Spec (.of F))))

def w945875 (R : Type) [Ring R] : Prop := ∃ φ : R ≃ (G ⟶ G), ∀ a b,
  φ (a * b) = φ b ≫ φ a ∧ (φ (a + b)).hom.hom = (φ a).hom.hom * (φ b).hom.hom

variable {G H} in
def kernel (f : G ⟶ H) : Set (Over.mk (w756521 i) ⟶ G.X) := {P | P ≫ f.hom.hom = 1}

def w623087 (X : ℕ) : Prop := (∃ f : G ⟶ H, (kernel i f).Finite) → ∃ f : G ⟶ H, (kernel i f).encard ≤ X
end

variable {K : w186652} (X : ℕ) (A B : w864268 K)

abbrev w199037 : Grp (Over (Spec (.of v864631))) := (Over.pullback (w756521 (algebraMap K v864631))).mapGrp.obj A.toGrp

abbrev w207321 : Type := A.v294081 (algebraMap K v864631)

variable {A} in
def v089970 (s : v864631 ≃ₐ[K] v864631) (P : w207321 A) : w207321 A :=
  (Over.homMk (w756521 (s : v864631 →+* v864631)) (by
    simp only [Over.mk_hom, w756521, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (w756521 (algebraMap K v864631)) ⟶ Over.mk (w756521 (algebraMap K v864631))) ≫ P

variable {A B} in
def w254602 (n : ℕ) (φ : w207321 A → w207321 B) : Prop := ∀ P Q, P ^ n = 1 → Q ^ n = 1 → φ (P * Q) = φ P * φ Q

def w974330 (x : v864631) : Prop := ∃ y, ∀ e : v864631 →+* ℂ, e y = starRingEnd ℂ (e x)

def w224377 : Prop := w623087 (algebraMap K v864631) A.toGrp B.toGrp X ∧ w623087 (RingHom.id _) (w199037 A) (w199037 B) X

def w739229 : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ n ≠ 0, ∀ φ : w207321 A → w207321 B, w254602 n φ →
  (∀ s P, P ^ n = 1 → φ (v089970 s P) = v089970 s (φ P)) →
    ∃ f : A.toGrp ⟶ B.toGrp, ∀ P : w207321 A, P ^ n = 1 → P ≫ f.hom.hom = φ P ^ N

def w434145 : Prop := ∀ n ≠ 0, ∀ H : Subgroup (w207321 A), (∀ P ∈ H, P ^ n = 1 ∧ ∀ s, v089970 s P ∈ H) →
  ∃ (N : ℕ) (u : A.toGrp ⟶ A.toGrp), 0 < N ∧ N ≤ X ∧ (∀ P : w207321 A, P ^ n = 1 → P ≫ u.hom.hom ∈ H) ∧
    (∀ P ∈ H, ∃ Q : w207321 A, Q ^ n = 1 ∧ Q ≫ u.hom.hom = P ^ N) ∧ (n.Prime → X < n → ∀ P ∈ H, P ≫ u.hom.hom = P)

def v693855 : Prop := ∀ n ≠ 0, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : w207321 A → w207321 A, w254602 n φ →
  (∀ (u : A.toGrp ⟶ A.toGrp) (P : w207321 A), P ^ n = 1 → φ (P ≫ u.hom.hom) = φ P ≫ u.hom.hom) →
    ∃ l : List (v864631 ≃ₐ[K] v864631), ∀ P, P ^ n = 1 → φ P ^ N = (l.map (v089970 · P)).prod

def w490614 : Prop :=
  {P : w207321 A | IsOfFinOrder P ∧ ∀ s, (∀ x, w974330 x → s x = x) → v089970 s P = P}.encard ≤ X ∧
    {P : A.v294081 (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def w580666 : Prop := A.v931964 ≠ 0 → ∀ l : ℕ, l.Prime →
  (∀ s : v864631 ≃ₐ[K] v864631, (∀ ζ, IsOfFinOrder ζ → s ζ = ζ) →
    ∃ k, ∀ P : w207321 A, P ^ l = 1 → v089970 (s ^ l ^ k) P = P) → l ≤ X

def w251431 : Prop := ∀ g d, ∃ S : Finset (Subring (w599178 g ℤ)), S.card ≤ bound g d ∧ (∀ R ∈ S, Order (bound g d) R) ∧
  ∀ (K : w186652) [NumberField K] (A : w864268 K), finrank ℚ K ≤ d → A.v931964 = g →
    (∃ R ∈ S, w945875 (w199037 A) R) ∧ ∃ R ∈ S, w945875 A.toGrp R

def w177800 : Prop := ∀ g d, ∃ S : Finset (LieSubalgebra ℚ (w599178 g ℚ) × w599178 g ℤ), S.card ≤ bound g d ∧
  (∀ x ∈ S, w194980 (bound g d) x) ∧
  ∀ (K : w186652) [NumberField K] (A : w864268 K), finrank ℚ K ≤ d → A.v931964 = g → ∀ σ,
    (∃ Λ, A.w248542 σ Λ) ∧ ∀ Λ, A.w248542 σ Λ → ∃ P j E, v359387 Λ P j ∧ v209832 j E ∧ (w431114 j, E) ∈ S

def v227629 : Prop := ∀ g d (K : w186652) [NumberField K] (A B : w864268 K), finrank ℚ K ≤ d → A.v931964 ≤ g →
  B.v931964 ≤ g → w224377 (bound g d) A B ∧ w739229 (bound g d) A B ∧ w434145 (bound g d) A ∧ v693855 (bound g d) A ∧
    w490614 (bound g d) A ∧ w580666 (bound g d) A

def w731238 : Prop := (∀ ζ, IsOfFinOrder ζ → w974330 ζ) ∧ ∀ (F : w186652) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, w974330 x

end w872523
