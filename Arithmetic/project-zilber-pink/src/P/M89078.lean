import P.M83926
import P.M02019
import P.M93026
import P.M90223
import P.M96787

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w651187.w559826
open w581521 Matrix Filter w399838.K w581521.w234091.w763171
def w625294 (D : w063846) (u : ℝ) : Prop := (∀ i, |D.y₀ i| ≤ u) ∧ ∀ x ∈ D.X, ∀ e : w295602 D.n ℝ, (∀ i, |e i| ≤ 1) →
  0 ≤ -((u • D.y₀ + e) ⬝ᵥ w825663 D.L ℝ *ᵥ x) ∧ ∀ i, |x i| ≤ -((u • D.y₀ + e) ⬝ᵥ w825663 D.L ℝ *ᵥ x)
theorem w278090 (D : w063846) : ∀ᶠ u in atTop, w625294 D u := by
  obtain ⟨C, C0, h⟩ := w883674 D.mem
  obtain ⟨K, K0, k⟩ := w746645 (w825663 D.L ℝ)
  filter_upwards [eventually_ge_atTop ‖D.y₀‖, eventually_ge_atTop ((D.n * K + 1) * C)] with u a b
  refine ⟨fun i => (norm_le_pi_norm D.y₀ i).trans a, fun x m e l => ?_⟩
  have c : e ⬝ᵥ w825663 D.L ℝ *ᵥ x ≤ D.n * (K * ‖x‖) :=
    (Finset.sum_le_card_nsmul Finset.univ (fun i => e i * (w825663 D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (l i)).trans ((norm_le_pi_norm (w825663 D.L ℝ *ᵥ x) i).trans (k x)))).trans_eq
      (by rw [Finset.card_fin, nsmul_eq_mul])
  have h1 := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right b (nonneg_of_mul_nonneg_right ((norm_nonneg x).trans (h x m)) C0)
  have : ‖x‖ ≤ -((u • D.y₀ + e) ⬝ᵥ w825663 D.L ℝ *ᵥ x) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith
  exact ⟨(norm_nonneg x).trans this, fun i => (norm_le_pi_norm x i).trans this⟩
theorem w523359 {D : w063846} {R : ℕ} (h : w224615 D R) : w580425 (A 150 R) (w625294 D) := by
  have := v783589.w175094.w975141 h.1
  have : w387423 (w975141 h.1) D 0 := ⟨h⟩
  unfold w625294
  exact w402775 (w975141 h.1) 150
theorem w296180 {D : w063846} {R b : ℕ} (h : w224615 D R) (l : A 153 R ≤ b) : w764516.w365036 D b := by
  obtain ⟨a, c⟩ := (v783589.w617739 _ (w693945.w641148 h.1)).1 _ (w523359 h) (w278090 D).frequently _ le_rfl
  have u : A 1 (A 150 R) * A 1 (A 150 R) + 1 ≤ b :=
    (w693945.ad h.1 (w693945.v665522 h.1 w693945.w400815.le w693945.w400815.le) (w693945.w220534 h.1 (by decide))).trans l
  generalize A 1 (A 150 R) = N at a c u
  have e : ∀ i, |(round (N * D.y₀ i) : ℝ) - N * D.y₀ i| ≤ 1 := fun i => (abs_sub_comm _ _).trans_le ((abs_sub_round _).trans (by norm_num))
  refine ⟨fun i => round (N * D.y₀ i), fun i => ?_, fun x m => ?_⟩
  · have v := abs_add_le (N * D.y₀ i) ((round (N * D.y₀ i) : ℝ) - N * D.y₀ i)
    rw [add_sub_cancel, abs_mul, Nat.abs_cast] at v
    have w : |(round (N * D.y₀ i) : ℝ)| ≤ b :=
      (v.trans (add_le_add (mul_le_mul_of_nonneg_left (a i) N.cast_nonneg) (e i))).trans (by exact_mod_cast u)
    exact_mod_cast w
  · have v := c x m _ e
    rw [show ((N : ℝ) • D.y₀ + fun i => (round (N * D.y₀ i) : ℝ) - N * D.y₀ i) = w729349 (w684624 fun i => round (N * D.y₀ i)) from
      funext fun i => by simp [w729349, w684624]] at v
    exact (pi_norm_le_iff_of_nonneg v.1).2 v.2
theorem w920927 : w691355 := fun _ g _ _ R _ h l => w296180 h ((w349825 g (n := 99) (by omega) R).trans l)
end w399838.w651187.w559826
