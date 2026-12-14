module
public import P.M92373

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v633830
open MvPolynomial w351061 Height w439130.V.w618655 w439130.V.v817492 w439130.One
open Fintype (card)

def w319058 : Prop := w426908 w747220

def w343747 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ),
  (∀ i, v992012 g (ρ i)) → (∀ l, x l ≠ 0) → v732650 ρ x v →
    ∃ (𝓛 : v963597 σ r) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.v074912 g ∧ 𝓛.w588642 x (Matrix.of v) A ∧
      𝓛.s = card σ ∧ 𝓛.v319926 = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def w054460 : Prop := ∀ M K : ℕ, 10 ≤ M → ∃ (B : ℕ → ℝ) (Q : ℕ → ℕ), B 0 ≤ 2 ^ M ^ (2 * K + 2) ∧
  (∀ k ≤ K, (M : ℝ) < B k) ∧ ∀ k < K, ((Q k : ℝ) + 2) ^ M * (1 + 2 ^ M) ≤ B k ∧
    (1 + M * 2 ^ M) / B k + M / ((Q k : ℝ) + 1) ≤ 1 / B (k + 1)

def w389789 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), w976274 a G → (w842788 a G fun g => 2 ^ G g) → w203833 a G →
  w247808 a G → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g Q : ℕ) (𝓛 : v963597 σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (H : ℝ),
  0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.v074912 g → 𝓛.w588642 x V A → ∑ i, logHeight₁ (x i) = H → w360535 x V (H / k) →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * 𝓛.v319926 ≤ H →
    w536890 (2 ^ G g) (x ∘ .inl) ∨ ∃ (w172253 : v963597 σ r) (A' : Matrix (Fin w172253.s) (σ ⊕ Fin r) ℚ),
      w172253.v074912 (G^[3] g) ∧ w172253.w588642 x V A' ∧ w172253.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → w172253.ρ i = rename .inr f) ∧
      w172253.v319926 ≤ 𝓛.v319926 + G^[3] g * max (2 ^ G g * 𝓛.v319926) (H / ((Q : ℝ) + 1))

def w852896 : Prop := w343747 → w054460 → w389789 → w448298

end w439130.v262029.w988133.v633830
