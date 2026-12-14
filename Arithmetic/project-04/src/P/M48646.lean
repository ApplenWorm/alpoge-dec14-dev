module
public import P.M10717

@[expose] public section

namespace w387988.w875162.w044109

open w351061 Module Matrix
open scoped Classical

def w716913 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), w266749 W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h

def w921285 : Prop := w113605 → w716913

def w973916 : Prop :=
  ∀ (L : PeriodPair) (u : ℂ), u ≠ 0 → ∃ Λ : PeriodPair, Λ.ω₁ = u * L.ω₁ ∧ Λ.ω₂ = u * L.ω₂ ∧
    (∀ z, z ∈ Λ.lattice ↔ u⁻¹ * z ∈ L.lattice) ∧
    (∀ z, Λ.weierstrassP z = u⁻¹ ^ 2 * L.weierstrassP (u⁻¹ * z)) ∧
    (∀ z, Λ.derivWeierstrassP z = u⁻¹ ^ 3 * L.derivWeierstrassP (u⁻¹ * z)) ∧
    Λ.g₂ = u⁻¹ ^ 4 * L.g₂ ∧ Λ.g₃ = u⁻¹ ^ 6 * L.g₃

def w915723 : Prop :=
  ∀ L : PeriodPair, ∃ Λ : PeriodPair, w707386 Λ ∧ Λ.lattice = L.lattice ∧
    (∀ z, Λ.weierstrassP z = L.weierstrassP z) ∧ (∀ z, Λ.derivWeierstrassP z = L.derivWeierstrassP z) ∧
    Λ.g₂ = L.g₂ ∧ Λ.g₃ = L.g₃

def w493229 {W : WeierstrassCurve v864631} (σ : v864631 ≃ₐ[ℚ] v864631)
    (P Q : W.toAffine.Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨ ∃ x y h h', P = .some x y h ∧ Q = .some (σ x) (σ y) h'

def w647418 : Prop :=
  ∀ (W : WeierstrassCurve v864631) (σ : v864631 ≃ₐ[ℚ] v864631), W.map (σ : v864631 →+* v864631) = W →
    ∀ P Q P' Q' : W.toAffine.Point, w493229 σ P P' → w493229 σ Q Q' → w493229 σ (P + Q) (P' + Q')

def w244594 : Prop :=
  ∀ (W : WeierstrassCurve v864631) (p : ℕ) (x y : ℂ) (h), W.Δ ≠ 0 → p.Prime →
    p • (.some x y h : (W.map (algebraMap v864631 ℂ)).toAffine.Point) = 0 →
      (∃ x' : v864631, (x' : ℂ) = x) ∧ ∃ y' : v864631, (y' : ℂ) = y

def w830807 : Prop := w778656 → w113605 → w293809 → w244594

def w039107 : Prop :=
  ∀ (W : WeierstrassCurve v864631) (Λ : PeriodPair) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → 3 ≤ p →
    w266749 (W.map (algebraMap v864631 ℂ)) Λ →
    ∃ (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → v864631),
      Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      (∀ h a, (x h a : ℂ) = Λ.weierstrassP (w734033 Λ h a) ∧
        (y h a : ℂ) = Λ.derivWeierstrassP (w734033 Λ h a)) ∧
      ∀ (σ : v864631 ≃ₐ[ℚ] v864631) (g : Matrix (Fin 2) (Fin 2) (ZMod p)),
        W.map (σ : v864631 →+* v864631) = W →
        (∀ (u v : v864631) (hT), 2 • (.some u v hT : W.toAffine.Point) = 0 → σ u = u ∧ σ v = v) →
        (∀ a, w493229 σ (e a) (e (a ᵥ* g))) →
          ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def w743343 : Prop :=
  w716913 → w244594 → w647418 → w039107

def w100712 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : F →+* v864631) (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ (W.map ι).toAffine.Point), 5 ≤ p → Function.Injective e →
    (∀ T, p • T = 0 → T ∈ e.range) → ¬ w763110 W p →
      ∃ (K : IntermediateField ℚ v864631) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (∀ t, ι t ∈ K) ∧ FiniteDimensional ℚ K ∧ finrank ℚ K ≤ 60 * finrank ℚ F ∧ w664135 A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, w493229 σ (e a) (e (a ᵥ* g))

def w803313 : Prop := w490877 → w100712

def w571332 : Prop :=
  ∀ (K : IntermediateField ℚ v864631) (δ : v864631) (f : Polynomial v864631), FiniteDimensional ℚ K →
    δ ^ 12 ∈ K → f ≠ 0 → f.natDegree ≤ 3 → (∀ i, f.coeff i ∈ K) →
      ∃ L : IntermediateField ℚ v864631, K ≤ L ∧ FiniteDimensional ℚ L ∧
        finrank ℚ L ≤ 72 * finrank ℚ K ∧ δ ∈ L ∧ ∀ r, f.IsRoot r → r ∈ L

def w137626 : Prop :=
  w778656 → w973916 → w915723 → w100712 → w571332 →
    w039107 → w981875

end w387988.w875162.w044109
