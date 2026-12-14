module
public import P.M61112
public import P.M81460

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w351061 w439130.V.w618655 w439130.One
open w439130.V.w214750.v126221 (subst)
open w439130.V.w564828 (w440787)
open Fintype (card)

structure v963597 (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] v963597.fintype

namespace v963597
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : v963597 σ r)

def v074912 (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, v992012 g (𝓛.R i)) ∧ ∀ i, v992012 g (𝓛.ρ i)

def v319926 : ℝ := 1 + ∑ k, ht (𝓛.c k)

def w718181 (x v : σ ⊕ Fin r → ℚ) : Prop := ∀ i, ∑ l, w021680 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure w588642 (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, w021680 𝓛.c x (𝓛.ρ i) = 0
  w746881 : aeval x (v882934 fun i => subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : w991101 (Finset.univ.map 𝓛.e) (fun i => subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.w718181 x (V i)
  w108307 : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  w717806 : ∀ k, 𝓛.w718181 x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, w021680 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def v645707 {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.w718181 x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r,
      (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
        ∀ l, w440787 w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def w984033 (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → ℚ) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, w913216 g (Sum.elim c' x) (ν b l)) ∧ 𝓛.v645707 x A ν Λ
end v963597

variable (a : ℕ) (G : ℕ → ℕ)

def w203833 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : v963597 σ r) (K k δ l y g Q : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.v074912 g → 𝓛.w588642 x V A → 𝓛.w984033 x A g Λ →
  (Q + 2) ^ G g * (𝓛.v319926 + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J → w360535 x V (J / k) →
    w739731 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def w842788 (Y : ℕ → ℕ) : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : v963597 σ r) (g : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a → (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.v074912 g →
  𝓛.w588642 x V A → w536890 (Y g) (x ∘ .inl) ∨ (w739731 (G g) (Y g * 𝓛.v319926) fun i => x (.inl (𝓛.e i))) ∨
    𝓛.w984033 x A (G g) (Y g * 𝓛.v319926)

end w439130.V.v817492
