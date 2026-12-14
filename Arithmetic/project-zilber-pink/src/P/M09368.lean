import P.M50531
import P.M89270
import P.M34262
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open MeasureTheory Filter Topology RealInnerProductSpace
section
variable (D : w063846) {r : ℕ} [Fact r.Prime]
end
def w073949 : Prop := w278842 (w185926 := (w399838.w930260.v836415 32)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∃ (p : ℕ → w295602 D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, ∃ i, 0 < m i ∧ w056596 D 1 (v089970 γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, w056596 D 1 y (p i) → m i ≤ {γ ∈ D.w499190 3 | w056596 D c (v089970 γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
theorem w073949.w570199 : w073949  → w329354  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w073949.coe : Coe (w073949 ) (w329354 ) := ⟨w073949.w570199⟩
end w581521.w926680
