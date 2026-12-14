import P.M89191

set_option autoImplicit false
noncomputable section
namespace w399838.w909238
open MvPolynomial Metric

def w322647 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P Q : MvPolynomial σ ℂ), w524132 R → w671894 R S →
  ¬ {z | ∃ b, S b ∧ eval b Q ≠ 0 ∧ z * eval b Q = eval b P}.Countable →
  ∃ c : ℂ → σ → ℂ, DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧ eval (c 0) Q ≠ 0 ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def w996076 : Prop := w446624 → w711017

end w399838.w909238
