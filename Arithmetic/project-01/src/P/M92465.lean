module
public import P.M62836
public import P.M18663
public import P.M06289
import P.M24649
public import P.M35967
import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

theorem w550369 {g M : ℕ} {c : ℝ} (hM : 0 < M) (hA : w396858 g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ → ∃ a : w935068 g M, 1 / 2 ≤ ‖w667951 M τ a‖ := by
  intro τ hτ
  have : NeZero M := ⟨hM.ne'⟩
  have hδ : (1 : ℝ) / w586235 g ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast w899859 g)
  have hC : w168131 g c (1 / 2) M := ((hA g le_rfl).1).mono hδ
  have hu : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℝ) / M) = 0 := by
    funext j
    simp
  have h1 := hC τ hτ 0 (by simp) 0 (by simp)
  have w965683 : w745677 τ 0 (0 : Fin g → ℝ) = 1 := by simp [w745677]
  have hw0 : w223043 0 (0 : Fin g → ℝ) = 1 := by simp [w223043]
  rw [hu, w965683, hw0, mul_one, norm_one, mul_one] at h1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
  have hle : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := div_le_self (by norm_num) hM1
  have w672386 : 1 / 2 ≤ ‖w844450 0 M τ 0 0‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (w844450 0 M τ 0 0)
    rw [norm_sub_rev, norm_one] at h2
    linarith
  obtain ⟨l, hl, w005232⟩ := w490293 hM (0 : Fin g → ℤ)
  have hsum := w005232 0 τ hτ.1 0
  rw [hu] at hsum
  have w378092 : ∀ c, w970752 0 M τ 0 c = w667951 M τ c := fun c => by
    rw [w667951]
    exact (w639509 M τ 0 c).symm
  obtain ⟨c₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c => ‖w667951 M τ c‖) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  calc 1 / 2 ≤ ‖w844450 0 M τ 0 0‖ := w672386
    _ = ‖∑ c, l c * w667951 M τ c‖ := by simp only [hsum, w378092]
    _ ≤ ∑ c, ‖l c‖ * ‖w667951 M τ c‖ :=
        (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ ≤ ∑ c, ‖l c‖ * ‖w667951 M τ c₀‖ := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hmax c (Finset.mem_univ _)) (norm_nonneg _)
    _ = (∑ c, ‖l c‖) * ‖w667951 M τ c₀‖ := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖w667951 M τ c₀‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = ‖w667951 M τ c₀‖ := one_mul _

theorem w598680 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ (M₀ : ℕ) (c₀ : ℝ), 0 < c₀ ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ →
      ∃ a : w935068 g M, c₀ ≤ ‖w667951 M τ a‖ := by
  obtain ⟨M₀, w140021⟩ := w624611 g hc
  exact ⟨M₀, 1 / 2, by norm_num, fun M hM w646646 =>
    w550369 w646646 (w140021 M hM)⟩

end w439130.w611278
