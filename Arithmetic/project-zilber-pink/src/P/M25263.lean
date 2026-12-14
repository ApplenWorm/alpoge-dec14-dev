import P.M31363
import P.M80093

set_option autoImplicit false
noncomputable section
namespace w399838.w814828
open Matrix w581521 w581521.w380013 NumberField
open w581521.w692049 (w793557 w962158 w269440 w277309)
open w581521.w306800 (w528174 w767388 w799124)
def w283410 {D : w063846} (p E : ℕ) (δ : w427199 D.n ℚ) : Prop :=
  (w280036 → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, w962158 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ True
def w275818 {D : w063846} (m p E : ℕ) (t : w295602 D.n ℤ) (γ : ℕ → w427199 D.n ℤ) (w : ℕ → w473129 D.n) (𝔱 : w508236 D.n) : Prop := 0 < m ∧
  ∀ (N : ℕ) (g : w427199 D.n ℚ), w692049.v080436 p N → D.Hom D g → g *ᵥ w684624 t = w684624 t → w962158 N g → (∃ A, w277309 (γ (N ^ 2)) * g = g * w277309 A) →
    Set.encard {Λ : Set (w427199 D.n ℚ) | ∃ (s : w427199 D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ w962158 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : w427199 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s ^ m * w277309 (w (N ^ 2))⁻¹.1 * g * w277309 A}} ≤ E
def w590871 {D : w063846} (m p E : ℕ) (U : w508236 D.n) (t : w295602 D.n ℤ) (y x : w295602 D.n ℝ) (γ : ℕ → w427199 D.n ℤ) (w : ℕ → w473129 D.n) (𝔱 : w508236 D.n) : Prop :=
  w275818 m p E t γ w 𝔱 ∧ x ∈ D.v460018 U y ∧ 𝔱 ≤ U ∧ (∀ M, w692049.v080436 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, w277309 (w M).1 *ᵥ a ∈ U) ∧ True
def v817012 (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
variable (S : w911996) (D : w063846) (R : ℕ)
section
variable (r₀ : ℕ) [Fact r₀.Prime]
def w134802 (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : w793557 p) y γ, w293723.w686899 v → w306800.w943200 D r₀ y → w217210 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → w767388 (S.C D) v y →
    (S.C D).w180751 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w269440 c p ∧ w283410 p (p ^ c') δ
def w185776 (c c' m : ℕ) : Prop := 0 < c ∧
  ∀ y k η U (t : w295602 D.n ℤ) (B : ℕ), w306800.w943200 D r₀ y → (S.C D).w231743 k y → (S.C D).v489348 k y η → v893965 D U t y → D.v699124 U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : w793557 p) γ, w293723.w686899 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).w180751 v.σ y y γ → w217210 r₀ (γ r₀) 1 → w799124 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w269440 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        w590871 m p E U t y x γ w 𝔱
def v426013 : Prop := (∃ c, ∃ c' ≤ R, ∃ ζ, w123946 R ζ ∧ w134802 S D r₀ c c' ζ) ∧
  (Lie.v114827 D.L → ∃ c, ∃ c' ≤ R, w185776 S D r₀ c c' (v817012 D.n))
end

end w399838.w814828
