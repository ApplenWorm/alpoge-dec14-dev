import P.M78325
import P.M15264
import P.M28769
import P.M33051
import P.M68042
import P.M29501
import P.M00409

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w790156
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

theorem w154650 {M n : ℕ} {c₀ J t : ℝ} (hM : c₀ ≤ M) (hT : 10 ^ 6 * ((w487940 M n : ℝ) + 1) ^ 3 ≤ t)
    (hK : t ^ w468998 M n ≤ J) (w463900 : Real.log J ≤ t) :
    w524132 n (w188202 M n) (w355463 M n) c₀ J t ∧ ∀ k ≤ w468998 M n, t ^ k ≤ J := by
  have m0 : (0 : ℝ) ≤ w487940 M n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ w487940 M n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have w894543 : (M : ℝ) ≤ w487940 M n := Nat.cast_le.2 (le_max_right _ _)
  have w778835 : (w487940 M n : ℝ) + 1 ≤ ((w487940 M n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((w487940 M n : ℝ) + 1) ≤ t := by linarith
  have w426652 : (20 : ℝ) ≤ t := by linarith
  have w857491 : ∀ k ≤ w468998 M n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hC : t ^ w355463 M n ≤ J := w857491 _ (by unfold w468998; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have w873598 : (w355463 M n : ℝ) ≤ t :=
    calc (w355463 M n : ℝ) ≤ w355463 M n * Real.log t := le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ w355463 M n) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := w463900
  have pos : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨⟨w463900, w426652.trans (by simpa using w857491 1 (by unfold w468998; omega)), by unfold w188202; omega,
    ⟨w873598, by linarith, by nlinarith⟩, hC, w857491 _ (by unfold w468998; omega)⟩, w857491⟩

theorem w772661 {A : v746865} (d : v622112 A) {c₀ : ℝ} {M n : ℕ} {J t : ℝ} (hc : d.w339979 c₀) (hM : c₀ ≤ M)
    (hT : 10 ^ 6 * ((w487940 M n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ w468998 M n ≤ J) (w463900 : Real.log J ≤ t) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) (card : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3) :
    ∃ S : w143928 d n, v037641 S (w188202 M n) J t ∧ w524132 n (w188202 M n) (w355463 M n) S.c₀ J t ∧ S.sizes = 𝔖 ∧ S.c₀ = c₀ := by
  obtain ⟨hB, w857491⟩ := w154650 hM hT hK w463900
  have m1 : n ≤ w487940 M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have w066881 : 10 ≤ w487940 M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have w258653 : (2 : ℝ) ≤ (w487940 M n : ℝ) := by exact_mod_cast (show 2 ≤ w487940 M n by omega)
  have w743280 : c₀ ≤ (w487940 M n : ℝ) := hM.trans (Nat.cast_le.2 (le_max_right _ _))
  have w426652 : (20 : ℝ) ≤ t := by linarith [hB.w115822.2.1, Nat.cast_nonneg (α := ℝ) n]
  have lifts := w439130.w181769.w523809 d hc (b := w188202 M n) (c := w333408 n) le_rfl m1 w066881 w258653 w743280 le_rfl le_rfl hT
    (w857491 _ (by unfold w468998; omega)) w463900
  have small : 3 * v066965 t < 1 - 1 / 2 := by
    have : v066965 t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) w426652) 2
    linarith
  obtain ⟨ζ, ζ', w647818, w453731⟩ := w381021 (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.w233750])
    (by linarith) small (w857491 _ (by unfold w468998; omega)) (by linarith [hB.w144903]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := w178017.w225716 (w439130.E.w178017.w727035.w631276 w439130.E.w178017.w727035.w180942)
    (w178017.w511461 w178017.w997364) (w178017.w810696 w439130.E.w178017.w734501) w178017.w619912 w178017.w533961.w093682
    ⟨w188202 M n, w355463 M n, c₀, J, t, hc, hB, ζ, ζ', w647818, w453731⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes, e⟩

end w439130.E.w790156
