import P.M06657

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w296983
open Complex Metric Filter Topology Function Set
variable {a R : ℕ} {f : V a → ℂ} {x : ℂ} {B : ℝ} {y : V a} {j : Fin a}
  (d : DifferentiableOn ℂ f (w544874 900 a)) (h : ∀ y ∈ w544874 900 a, ‖f y‖ * ∏ j, ‖y j‖ ^ R ≤ B)
include d h

theorem w755921 {α : Fin a → ℤ} (l : ∀ j, α j ≤ R) (b : ∀ j, ∀ y ∈ w544874 900 a, w488775 fun t => f (update y j t) * t ^ α j) (m : y ∈ w544874 800 a) :
    ‖f y‖ * ∏ j, ‖y j‖ ^ α j ≤ B := by
  suffices ∀ (S : Finset (Fin a)) y, (∀ j, y j ∈ D) → (∀ j ∉ S, ‖y j‖ = 850) → ‖f y * ∏ j, y j ^ α j‖ ≤ B by
    simpa only [norm_mul, norm_prod, norm_zpow] using this _ y (fun j => ⟨mem_closedBall_zero_iff.2 (by linarith [(m j).2]), (m j).1⟩)
      fun j n => (n (Finset.mem_univ j)).elim
  refine Finset.induction (fun y m e => le_trans ?_ (h y fun j => w457948 (m j))) fun j S _ ih y m e => ?_
  · rw [norm_mul, norm_prod]
    gcongr with j
    rw [norm_zpow, e j (by simp), ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (l j)
  have p : ∀ t, f (update y j t) * ∏ i, update y j t i ^ α i = (∏ i ∈ {j}ᶜ, y i ^ α i) * (f (update y j t) * t ^ α j) := fun t => by
    rw [v504839 fun i t => t ^ α i]
    ring
  have := w163896 d (fun j => w457948 (m j)) (b j y fun j => w457948 (m j)) _ (fun t i c => (congrArg norm (p t)).symm.trans_le
    (ih _ ((forall_update_iff y fun _ t => t ∈ D).2 ⟨i, fun i _ => m i⟩) ((forall_update_iff y fun i t => i ∉ S → ‖t‖ = 850).2
      ⟨fun _ => c, fun i n n' => e i (by simp [n, n'])⟩))) (m j)
  rwa [← p, update_eq_self] at this
end w399838.v999912.w296983
