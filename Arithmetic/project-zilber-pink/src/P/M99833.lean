import P.M07053

set_option autoImplicit false
namespace w581521.w569026
open W (v699051 w748115)
def w672565 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : w063846) p (N : ℕ), D.n ≤ n → v699051 D → v699051 D' → w748115 D' D p N N → |(w825663 D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.w499190 (M * q), ∃ γ ∈ D.w499190 (3 * M), w926680.w277309 γ * p = p * w926680.w277309 γ'
end w581521.w569026
