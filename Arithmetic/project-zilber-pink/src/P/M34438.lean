import P.M03930
import P.M89270
import P.M34262
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open scoped Classical
def w326734 : Prop := w246695 (w185926 := (w399838.w930260.v836415 48)) (Sₜ := w399838.w930260.w632472.top) fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, w534867 D (D.w499190 3) k₀ u₀ ∧ (∀ y ∈ D.X, w225675 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, w816164 D Γ Y → w925012 D B (t i) l → w380327 D Γ l k f → (∃ C', ∀ y ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (w225675 D k f '' w409063 D (w093127 l)) C → ∃ y ∈ w409063 D (w093127 l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * w225675 D (k₀ + k) (u₀ * f) y)
theorem w326734.w570199 : w326734  → w864901  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w326734.coe : Coe (w326734 ) (w864901 ) := ⟨w326734.w570199⟩
def w747308 : Prop := w246695 (w185926 := (w399838.w930260.v836415 16)) (Sₜ := w399838.w930260.w632472.top) fun c D X y t => w524132 D ∧ w739545 D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, w039537 (t i) v = -v) → v = 0) ∧
  ∀ i, D.v463352 D (t i) ∧ t i * t i = 1 ∧ w039537 (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (w093127 '' w137743 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (w295602 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, w039537 (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, w925012 D B (t i) l → D.v463352 D l ∧ l * l = 1 ∧ w921278 ((X + B + 2) ^ c) l
theorem w747308.w570199 : w747308  → w040726  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w747308.coe : Coe (w747308 ) (w040726 ) := ⟨w747308.w570199⟩
def w411986 : Prop := w278842 (w185926 := (w399838.w930260.v836415 8)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ B α y T, D.v463352 D α → w921278 B α → w379299 D (w093127 α) ∧ D.v463352 D α⁻¹ ∧ w921278 ((X + B + 2) ^ c) α⁻¹ ∧
  (w739545 D T y → w739545 D ((X + B + T + 2) ^ c) (w039537 α y)) ∧ (w467740 D T y → w467740 D ((X + B + T + 2) ^ c) (w039537 α y)) ∧
    (B = 1 → w921278 1 α⁻¹ → (w739545 D T y → w739545 D T (w039537 α y)) ∧ (w467740 D T y → w467740 D T (w039537 α y)))
theorem w411986.w570199 : w411986  → w342847  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w411986.coe : Coe (w411986 ) (w342847 ) := ⟨w411986.w570199⟩
end w581521.w569026
