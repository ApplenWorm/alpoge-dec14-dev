module
public import P.M31420

@[expose] public section

namespace w439130.v262029.v131027

open Real UpperHalfPlane w387988
open scoped Classical

noncomputable def w295953 (c : ZMod 48) (β : ℝ) : ℝ :=
  ∑' k : ℤ, exp (-β * ((c.val : ℝ) + 48 * k) ^ 2)

def w644320 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ),
    ∑ x : ZMod p, ‖w558251 c τ x‖ ≤ w295953 c (2 * π * τ.im / (48 * p))

def w277451 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    w295953 c (4 * π * τ.im / (48 * p)) ≤ 2 * ∑ x : ZMod p, ‖w558251 c τ x‖ ^ 2

def w790239 : Prop :=
  ∀ (c : ZMod 48) (β : ℝ), 0 < β →
    w295953 c β ^ 2 ≤ 4 * (1 + 1 / √β) * w295953 c (2 * β)

def w615163 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), 100 ≤ p → τ ∈ ModularGroup.fd →
    (∑ x : ZMod p, ‖w558251 c τ x‖) ^ 2 ≤
      100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖w558251 c τ x‖ ^ 2

def w145370 : Prop := w644320 → w277451 → w790239 → w615163

def w164285 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p), 5 ≤ p →
    w320466 (w558251 c τ) a b = ∑' d : ℤ, ∑' j : ℤ,
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0

def w654615 : Prop :=
  ∀ (β θ : ℝ) (u₀ : ℤ) (M : ℕ), 0 < β → 1 ≤ M →
    ‖∑' j : ℤ, (exp (-β * ((u₀ : ℝ) + M * j) ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * ((u₀ : ℝ) + M * j) * θ)‖ ≤
      (1 + 2 * √(π / β) / M) * exp (-(π ^ 2 * (M * θ - round (M * θ)) ^ 2 / (β * M ^ 2)))

def w777435 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), (2 : ℝ) ^ 200 ≤ p → τ ∈ ModularGroup.fd →
    τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) → ∀ a b : ZMod p,
      ‖w320466 (w558251 c τ) a b‖ ≤ (∑ x : ZMod p, ‖w558251 c τ x‖ ^ 2) / (p : ℝ) ^ 9 ∨
        ∃ a' b' : ℤ, a = 48 * a' ∧ 2 * b = b' ∧ |(a' : ℝ)| ≤ log p * √(p / τ.im) ∧
          |(b' : ℝ)| ≤ 100 * log p * √(p * τ.im)

def w194206 : Prop := w164285 → w654615 → w277451 → w777435

def w539337 : Prop := w615163 → w777435 → w387988.w412508

end w439130.v262029.v131027
