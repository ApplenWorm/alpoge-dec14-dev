import P.M41079
import P.M19799

set_option autoImplicit false
noncomputable section
namespace w581521.w293723
open Matrix Complex w063846 NumberField
open w692049 (w793557 w137743 w269440 w555103)
open w306800 (w767388 w528174 w943200 w799124)

def w686899 {p : ℕ} (v : w793557 p) : Prop := ∃ (_ : Fact p.Prime) (j : ℂ ≃+* ℂ_[p]), ∀ a, v.ν a = ‖j a‖
def w435401 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (τ : L →+* ℂ) (σ : L ≃ₐ[K] L) (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime → ¬ (p : ℤ) ∣ discr L → Q.IsMaximal →
  Ideal.absNorm (Q.under (𝓞 K)) = p → IsArithFrobAt (𝓞 K) σ Q → ∃ v : w793557 p, w686899 v ∧ (∀ a, v.σ (τ a) = τ (σ a)) ∧
    (∀ a : 𝓞 L, v.ν (τ a) < 1 ↔ a ∈ Q) ∧ ∀ (a : K) (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (τ (algebraMap K L a) - q) < ε
def w021439 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : w793557 p) y γ, w686899 v → w943200 D r₀ y → w217210 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → w767388 (S.C D) v y →
    (S.C D).w180751 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w269440 c p ∧ w137743 p (p ^ c') γ w δ
def w870567 (S : w911996) : Prop := w280036 → ∀ D, Top.w976102 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : w295602 D.n ℤ) (B : ℕ), w943200 D r₀ y → (S.C D).w231743 k y → (S.C D).v489348 k y η → D.w668408 U y → D.v699124 U B →
  (∀ i, |t i| ≤ B) → w684624 t ∈ U → (∀ a ∈ U, ad D.L ℚ (w684624 t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (w684624 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : w793557 p) γ, w686899 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).w180751 v.σ y y γ → w217210 r₀ (γ r₀) 1 → w799124 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w269440 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        w692049.Sub p E U t y x γ w 𝔱
theorem w154464 {S : w911996} (h : w306800.w021439 S) : w021439 S := fun D s r₀ _ hr =>
  let ⟨c, c', ζ, a, b, f⟩ := h D s r₀ hr
  ⟨c, c', ζ, a, b, fun p v y γ _ => f p v y γ⟩

variable {n l : ℕ} (H : w555103 n l) (Λ : w476069.v574918 l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def w875043 (μ : Fin l → ℤ) (b : w427199 n R) : Prop := ∃ k ∈ w476069.G H Λ A, ∃ k' ∈ w476069.G H Λ A, b = k * H.w857491 μ ϖ * k'
def w564480 (ν : Fin l → ℤ) (k : w427199 n R) : Prop := k ∈ w476069.G H Λ A ∧ H.w857491 (-ν) ϖ * k * H.w857491 ν ϖ ∈ w476069.G H Λ A
def w195121 : Prop := w476069.v783589 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, w476069.v886995 O ϖ → w476069.v364617 c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → w875043 H Λ O.toSubring ϖ μ b →
    w875043 H Λ O.toSubring ϖ μ (H.w857491 (-ν) ϖ * b * H.w857491 ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ w476069.G H Λ O.toSubring, ∀ u, w * H.w857491 μ u = H.w857491 μ' u * w) ∧ w564480 H Λ O.toSubring ϖ ν k₀ ∧
      w564480 H Λ O.toSubring ϖ (ν + μ') k ∧ w564480 H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.w857491 μ' ϖ * k'
def w810433 : Prop := w476069.v783589 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  w476069.v364617 c O.toSubring → ∀ ν k, w564480 H Λ O.toSubring ϖ ν k → ∃ B : w427199 _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ w476069.T H O.toSubring ∧
    w564480 H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B

end w581521.w293723
