module

public import P.M45704
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace w920300

open Complex

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def w150584 (sh : G → ℕ → ℝ) (σ : G) (s : ℂ) (pj : ℕ × ℕ) : ℂ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    (Real.log pj.1 * ∑ c with c ^ pj.2 = σ, sh c pj.1 : ℝ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s))
  else 0

structure v478720 (sh : G → ℕ → ℝ) where
  idx : Type
  [fin : Fintype idx]
  fn : idx → ℂ → ℂ
  coef : G → idx → ℂ
  C : ℝ
  B : ℝ
  w112260 : ∀ k, Differentiable ℂ (fn k)
  w566979 : ∀ k s, 1 / 2 < s.re → fn k s ≠ 0
  w127987 : ∀ k s, 0 ≤ s.re → ‖fn k s‖ ≤ C * (1 + ‖s‖) ^ B
  lower : ∀ k (t : ℝ), 1 / C ≤ ‖fn k (2 + t * I)‖
  w611589 : ∀ σ k, coef σ⁻¹ k = starRingEnd ℂ (coef σ k)
  w930249 : ∀ σ s, 1 < s.re → HasSum (w150584 sh σ s)
    (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, coef σ k * (deriv (fn k) s / fn k s))

attribute [instance] v478720.fin

noncomputable def v478720.v384309 {sh : G → ℕ → ℝ} (D : v478720 sh) (γ : ℝ) (σ : G) : ℂ :=
  ∑ k, D.coef σ k * (analyticOrderNatAt (D.fn k) (1 / 2 + γ * I) : ℂ)

end w920300
