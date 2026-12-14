module

public import P.M07498
public import P.M21169
public import P.M36267
public import P.M67268

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492 w357961.w080701.w063112

theorem w760089 (w : w178017) {T w139207 lo : ℝ} (hT : 100 ≤ T) (w342570 : 100 ≤ w139207) (hlo : 1 ≤ lo)
    (w404857 : lo ≤ w139207) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) (hH : H Z ≤ 4 * T) :
    ∃ x' : w.A.M.F, w.A.w152852 x' ∧ w327685 x' (w280600 w139207 T) ∧ w.d.D x' ≤ 2000 * (lo * T + lo + 1) ∧
      dist x' (lo.toNNReal • w851296 w.A.tow058570 Z) ≤ 3 ∧
      (∀ P : Nat.Primes, dist (w.A.w420401 P x') (lo.toNNReal • w851296 (w.A.res P) Z) ≤ 3) ∧
      w225675 x' ^ 2 ≤ 10 * w139207 ^ 2 * T := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w837062 : H Z ≤ T ^ 2 := by nlinarith
  have w154330 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w623814 : Real.log lo ≤ w139207 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w463900 : Real.log (T * lo) ≤ T + w139207 := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : lo * 20 * T * (1 + Real.log (T * lo)) + 3 ≤ (w280600 w139207 T : ℝ) := by
    have h1 : lo * 20 * T * (1 + Real.log (T * lo)) ≤ w139207 * 20 * T * (1 + T + w139207) := by
      have w308160 : 0 ≤ 1 + Real.log (T * lo) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * lo); linarith
      calc lo * 20 * T * (1 + Real.log (T * lo)) ≤ w139207 * 20 * T * (1 + Real.log (T * lo)) := by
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
  obtain ⟨y, hf, hint, hD, hd, hP⟩ := w729544 w.w727006 w512847 w857782 w837062 hlo hR₀
  refine ⟨y, hf, hint, hD, hd, hP, ?_⟩
  have w484146 : w225675 (w851296 w.A.tow058570 Z) ^ 2 = H Z := w761826 w512847
  have w035044 : w225675 (w851296 w.A.tow058570 Z) ≤ 2 * √T := by
    have h0 : 0 ≤ w225675 (w851296 w.A.tow058570 Z) := dist_nonneg
    have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith [Real.sqrt_nonneg T]
  have hny : w225675 y ≤ 3 + lo * (2 * √T) := by
    have h1 : w225675 y ≤ dist y (lo.toNNReal • w851296 w.A.tow058570 Z) + w225675 (lo.toNNReal • w851296 w.A.tow058570 Z) :=
      dist_triangle _ _ _
    rw [w903466.w889675, Real.coe_toNNReal _ (by linarith)] at h1
    have : lo * w225675 (w851296 w.A.tow058570 Z) ≤ lo * (2 * √T) := mul_le_mul_of_nonneg_left w035044 (by linarith)
    linarith
  have hy0 : 0 ≤ w225675 y := dist_nonneg
  have w941848 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
  have hb : lo * (2 * √T) ≤ w139207 * (2 * √T) := mul_le_mul_of_nonneg_right w404857 (by positivity)
  have hsq : (3 + w139207 * (2 * √T)) ^ 2 ≤ 10 * w139207 ^ 2 * T := by
    nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - w139207 * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
  nlinarith

end w883580
