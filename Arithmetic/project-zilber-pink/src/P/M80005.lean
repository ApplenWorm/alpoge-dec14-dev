module
public import P.M64671
public import P.M60992
public import P.M67268

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w651274
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w784215 (w : w178017 L) {T w139207 t : ℝ} (hT : 100 ≤ T) (w342570 : 100 ≤ w139207) (w916902 : w.w809109 ≤ T)
    (w038255 : 1 ≤ t) (ht : t ≤ w139207) {Θ : Type} [Fintype Θ] (Z : w131897 → Θ) (w512847 : w369767 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) :
    ∃ y : w.W.M.F, w.w152852 y ∧ w327685 y (w280600 w139207 T) ∧ w.v319926 y ≤ w139207 ^ 2 * T ^ 2 ∧
      dist y (t.toNNReal • w851296 w.W Z) ≤ 3 ∧
      (∀ P ∈ w.w467740, dist (w.v040221 P y) (t.toNNReal • w851296 (w.A.res P) Z) ≤ 3) ∧
      w225675 y ^ 2 ≤ 10 * w139207 ^ 2 * T := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w820612 : Loc Z := w512847.1
  have w523757 : w357961.w080701.H Z ≤ 2 * T := by
    rw [w369767.H w512847]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card Θ)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp h0).mpr hΘ
  have w837062 : w357961.w080701.H Z ≤ T ^ 2 := by nlinarith
  have w154330 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos w404670).trans (by linarith)
  have w270896 : Real.log t ≤ w139207 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w463900 : Real.log (T * t) ≤ T + w139207 := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : t * 20 * T * (1 + Real.log (T * t)) + 3 ≤ (w280600 w139207 T : ℝ) := by
    have h1 : t * 20 * T * (1 + Real.log (T * t)) ≤ w139207 * 20 * T * (1 + T + w139207) := by
      have w308160 : 0 ≤ 1 + Real.log (T * t) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * t); linarith
      calc t * 20 * T * (1 + Real.log (T * t)) ≤ w139207 * 20 * T * (1 + Real.log (T * t)) := by
            apply mul_le_mul_of_nonneg_right _ w308160
            nlinarith
        _ ≤ w139207 * 20 * T * (1 + T + w139207) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : w139207 * 20 * T * (1 + T + w139207) + 3 ≤ w139207 ^ 2 * T ^ 2 := by
      have a1 : 20 * w139207 * T ^ 2 ≤ w139207 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right w342570 (by positivity : (0:ℝ) ≤ w139207 * T ^ 2)
        nlinarith [this]
      have a2 : 20 * w139207 ^ 2 * T ≤ w139207 ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ w139207 ^ 2 * T)
        nlinarith [this]
      have a3 : 20 * w139207 * T + 3 ≤ w139207 ^ 2 * T ^ 2 / 5 := by
        have hbt : 10000 ≤ w139207 * T := by nlinarith
        have := mul_le_mul_of_nonneg_right hbt (by positivity : (0:ℝ) ≤ w139207 * T)
        nlinarith [this]
      nlinarith
    have h3 : w139207 ^ 2 * T ^ 2 ≤ (w280600 w139207 T : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨y, hf, hint, hD, hd, -, hP⟩ := w729544 w w820612 w857782 w837062 w038255 hR₀
  refine ⟨y, hf, hint, ?_, hd, hP, ?_⟩
  · have hX : 0 ≤ t * T + t + 1 := by positivity
    have e1 : w.w809109 * (t * T + t + 1) ≤ T * (t * T + t + 1) := mul_le_mul_of_nonneg_right w916902 hX
    have e2 : T * (t * T + t + 1) ≤ w139207 ^ 2 * T ^ 2 := by
      have w747348 : t * T ≤ w139207 * T := mul_le_mul_of_nonneg_right ht w404670.le
      have w583709 : w139207 * T + w139207 + 1 ≤ w139207 ^ 2 * T := by nlinarith
      nlinarith
    linarith
  · have w484146 : w225675 (w851296 w.W Z) ^ 2 = w357961.w080701.H Z := w761826 w820612
    have w035044 : w225675 (w851296 w.W Z) ≤ 2 * √T := by
      have h0 : 0 ≤ w225675 (w851296 w.W Z) := dist_nonneg
      have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [Real.sqrt_nonneg T]
    have hny : w225675 y ≤ 3 + t * (2 * √T) := by
      have h1 : w225675 y ≤ dist y (t.toNNReal • w851296 w.W Z) + w225675 (t.toNNReal • w851296 w.W Z) :=
        dist_triangle _ _ _
      rw [w903466.w889675, Real.coe_toNNReal _ (by linarith)] at h1
      have : t * w225675 (w851296 w.W Z) ≤ t * (2 * √T) := mul_le_mul_of_nonneg_left w035044 (by linarith)
      linarith
    have hy0 : 0 ≤ w225675 y := dist_nonneg
    have w941848 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
    have hb : t * (2 * √T) ≤ w139207 * (2 * √T) := mul_le_mul_of_nonneg_right ht (by positivity)
    have hsq : (3 + w139207 * (2 * √T)) ^ 2 ≤ 10 * w139207 ^ 2 * T := by
      nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - w139207 * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
    nlinarith

end w883580.Field.v690086.w651274
