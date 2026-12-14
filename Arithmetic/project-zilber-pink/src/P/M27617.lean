import P.M99833
import P.M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
namespace w581521.w569026
open W (v699051 w748115)
def w540033 : Prop := ∀ n, w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 16) w399838.w930260.w943200 fun (c : ℕ) => ∀ (D D' : w063846) p (N : ℕ), D.n ≤ n → v699051 D → v699051 D' → w748115 D' D p N N → |(w825663 D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.w499190 (M * q), ∃ γ ∈ D.w499190 (3 * M), w926680.w277309 γ * p = p * w926680.w277309 γ'
theorem w540033.w570199 : w540033  → w672565  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w540033.coe : Coe (w540033 ) (w672565 ) := ⟨w540033.w570199⟩
end w581521.w569026
