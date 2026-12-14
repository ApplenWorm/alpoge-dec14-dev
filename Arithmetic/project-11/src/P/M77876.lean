import P.M12451
import P.M39810
import P.M70215
import P.M78325
import P.M15264
import P.M28769
import P.M33051
import P.M68042

noncomputable section
namespace w439130.w873140
open w357961 w357961.w075803 w357961.w075803.w700974 w903466 E E.w790156 E.w969710

theorem w479996 {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((w403962.w847092 2000 n : ℝ) + 1) ^ 3 ≤ t) (w513829 : t ^ (v533259 n * 530) ≤ J)
    (w463900 : Real.log J ≤ t) : w403962.w799988 n (v533259 n) (v533259 n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ w403962.w847092 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ w403962.w847092 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have w066881 : 2000 ≤ w403962.w847092 2000 n := le_max_right _ _
  have w778835 : (w403962.w847092 2000 n : ℝ) + 1 ≤ ((w403962.w847092 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((w403962.w847092 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have w857491 : ∀ k ≤ v533259 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans w513829
  have w737277 : t ≤ J := by simpa using w857491 1 (by unfold v533259; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (v533259 n * 530) ≤ J := w513829
  have w873598 : ((v533259 n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((v533259 n * 530 : ℕ) : ℝ) ≤ (v533259 n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (v533259 n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := w463900
  exact ⟨w463900, by linarith, by unfold v533259; omega, ⟨w873598, by linarith, by nlinarith⟩, hC,
    w857491 _ (by unfold v533259; omega)⟩

theorem w859533 {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((w403962.w847092 2000 n : ℝ) + 1) ^ 3 ≤ t) (w513829 : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ w403962.w847092 2000 n := Nat.cast_nonneg _
  have w778835 : (1 : ℝ) ≤ ((w403962.w847092 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have w702372 : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans w513829)
  have w857491 : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem w213048 : w396141 := by
  intro hL A d hc n J t 𝔖 hn hT w513829 w578199 h𝔖 card
  have hB := w479996 hT w513829 (w859533 hn hT w513829 w578199)
  have w426652 : (20 : ℝ) ≤ t := by linarith [hB.w959163.2.1, Nat.cast_nonneg (α := ℝ) n]
  have w857491 : ∀ k ≤ v533259 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans w513829
  have lifts := hL d hc n J t hn hT hB.w972475 w578199
  have small : 3 * w790156.v066965 t < 1 - 1 / 2 := by
    have : w790156.v066965 t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) w426652) 2
    linarith
  obtain ⟨ζ, ζ', w647818, w453731⟩ := w381021 (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.w376248])
    (by linarith) small (w857491 _ (by unfold v533259; omega)) (by linarith [hB.w310904]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := w790156.w178017.w225716 (w403962.w017515 w403962.w071703)
    (w790156.w178017.w511461 w790156.w178017.w997364) (w790156.w178017.w810696 w403962.w829716)
    w790156.w178017.w619912 w790156.w178017.w533961.w093682
    ⟨v533259 n, v533259 n * 530, 2000, J, t, hc, hB, ζ, ζ', w647818, w453731⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end w439130.w873140
