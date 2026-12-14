import P.M50111
import P.M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.W
open Matrix Complex Filter Topology
open w581521.w964983 (w379299 v376252)
variable (D : w063846)
def w753326 : Prop := ∀ n, w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 16) w399838.w930260.w943200 fun (c : ℕ) => ∀ D : w063846, D.n ≤ n → ∀ t k f (r : ℝ), w379299 D t → t * t = 1 → D.w750543 f → 0 < k → 0 ≤ r →
  (∀ y ∈ w409063 D t, w225675 D k f y ≤ 1) → ∀ x ∈ w409063 D t, ∀ y ∈ w409063 D t, w056596 D r x y → |w225675 D k f x - w225675 D k f y| ≤ c * k * r
theorem w753326.w570199 : w753326  → w770704  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w753326.coe : Coe (w753326 ) (w770704 ) := ⟨w753326.w570199⟩
end w581521.W
