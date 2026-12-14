import P.M07053

set_option autoImplicit false
namespace w581521.w569026
open W (v699051 w748115 w039537 v200799 Int)
def w818260 : Prop := ∀ (D D' : w063846) p (N X : ℕ), v699051 D → v699051 D' → w748115 D' D p N X → ∃ j : w295602 D'.n ℝ → ℂ, D'.w750543 j ∧
  (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ D'.w499190 M', ∃ γ ∈ D.w499190 M, w926680.w277309 γ * p = p * w926680.w277309 γ') → D.w387038 M w f →
    D'.w387038 M' (D.n / D'.n * w) fun y => j y ^ w * f (w039537 p y)) ∧ ∀ M w r (z : w295602 D.n ℝ → Fin r → ℂ) Δ M' k f, v200799 D M w z Δ →
      0 < M' → D'.w387038 M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (w039537 p y)
end w581521.w569026
