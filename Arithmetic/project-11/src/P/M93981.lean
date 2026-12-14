import P.M95527
import P.M23309

section

namespace w403962

open NumberField

theorem w351061.w588642.mono {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : w351061.w588642 d ε A) :
    w351061.w588642 d ε' A := by
  intro F _ _ hF x h0 h1
  have := mul_le_mul_of_nonneg_right hε (w439130.w293640 x)
  linarith [h F hF x h0 h1]

theorem w693328 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ w439130.v896959.w500368 d r s l m κ ∧ 50 * d ≤ w439130.v896959.w500368 d r s l m κ ∧
      ∀ j < d + 1, w439130.v896959.v387176 d s l m κ j ≤ w439130.v896959.w500368 d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < w439130.v896959.w355979 m * (l + s + 1) + w439130.v896959.w354531 d κ (d + 1) := by
    unfold w439130.v896959.w355979; positivity
  have h2 : 100 * d * r ^ 4 ≤ w439130.v896959.w500368 d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : w439130.v896959.w355979 m * (l + s + 1) + w439130.v896959.w354531 d κ (d + 1) ≤
      w439130.v896959.w500368 d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj.le))

theorem w652662 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    7 * d * ∑ i ∈ Finset.range j, w439130.v896959.w354531 d κ (i + 1) ≤ w439130.v896959.w354531 d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : w439130.v896959.w354531 d κ (j + 1 + 1) = 8 * d * w439130.v896959.w354531 d κ (j + 1) := by
      unfold w439130.v896959.w354531; ring
    have := Nat.le_mul_of_pos_left (w439130.v896959.w354531 d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem w943519 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) :
    w439130.v896959.w354531 d κ i ≤ w439130.v896959.w354531 d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem w146035 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    8 * d * (κ + 1) ≤ w439130.v896959.w354531 d κ (j + 1) := by
  simpa [w439130.v896959.w354531] using w943519 hd κ (show 1 ≤ j + 1 by omega)

theorem w893217 (x : ℤ) : 0 ≤ w439130.v023688 x :=
  Real.log_nonneg (le_max_left _ _)

theorem w661367 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ w439130.v896959.w168457 x :=
  Real.log_nonneg (le_max_left _ _)

theorem w604207 (F : Type) [Field F] [NumberField F] :
    1 ≤ w439130.v896959.w627752 F := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg this
  unfold w439130.v896959.w627752
  linarith

theorem w939210 (x y : ℤ) : w439130.v023688 (x * y) ≤ w439130.v023688 x + w439130.v023688 y := by
  unfold w439130.v023688
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem w191515 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← Algebra.coe_norm_int x]
    simp
  rw [h, Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ,
    ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem w580970 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    w439130.v023688 (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * w439130.v896959.w168457 x := by
  unfold w439130.v023688 w439130.v896959.w168457
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
    (max_le (one_le_pow₀ (le_max_left _ _)) ((w191515 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem w162795 {F : Type} [Field F] [NumberField F] {c : ℤ} (hc : |c| ≤ 3) :
    w439130.v896959.w168457 (c : 𝓞 F) ≤ 2 := by
  have h1 : house ((c : 𝓞 F) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : canonicalEmbedding F ((c : 𝓞 F) : F) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house ((c : 𝓞 F) : F)) by positivity)
  have h3 : max 1 (house ((c : 𝓞 F) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold w439130.v896959.w168457
  linarith

end w403962
