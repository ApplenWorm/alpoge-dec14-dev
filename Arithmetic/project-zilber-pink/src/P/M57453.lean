module
public import P.M08549
import P.M03445

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580.Field.v690086.w020183
open w883580

theorem w516911 {T β Λ : ℝ} {a cH aH c : ℕ} (w879478 : 100 ≤ T) (w874779 : T ^ c ≤ β) (hΛ : (β * T) ^ c ≤ Λ)
    (w934672 : aH = a * cH) (ha : 1 ≤ a) (hc : 20 * (aH + 2 * a) ≤ c) (w148024 : 4 * (a + 1) ≤ c) :
    T ≤ (β * T ^ a) ^ (cH + 1) ∧ (T ^ a)⁻¹ ≤ 1 / T ∧ β⁻¹ ≤ ((T ^ a)⁻¹ / T) ^ 4 ∧
      ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ^ 20 ≤ Λ ∧ (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
  have w857782 : 1 ≤ T := by linarith
  have w404670 : 0 < T := by linarith
  have w195375 : 1 ≤ β := (one_le_pow₀ w857782).trans w874779
  have w813904 : 1 ≤ β * T := by nlinarith
  have w313674 : ∀ m, m ≤ c → T ^ m ≤ β := fun m hm => (pow_le_pow_right₀ w857782 hm).trans w874779
  have w553500 : T ≤ T ^ a := le_self_pow₀ w857782 (by omega)
  have w014993 : β * T ^ a ≤ (β * T) ^ a := w020183.w551011 w195375 w404670.le (by omega)
  have w096465 : 1 ≤ β * T ^ a := one_le_mul_of_one_le_of_one_le w195375 (w857782.trans w553500)
  have w005553 : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) := by gcongr
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, w934672]; ring_nf
  have w607066 : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + 2 * a) := by
    have h2 : T ^ a ≤ (β * T) ^ a := by
      gcongr; exact le_mul_of_one_le_left w404670.le w195375
    calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a := by gcongr
      _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  refine ⟨(w553500.trans (le_mul_of_one_le_left (by positivity) w195375)).trans (le_self_pow₀ w096465 (by omega)),
    by rw [one_div]; exact inv_anti₀ w404670 w553500, ?_, ?_, w005553⟩
  · have h : ((T ^ a)⁻¹ / T) ^ 4 = (T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (w313674 _ w148024)
  · rw [div_inv_eq_mul]
    calc ((β * T ^ a) ^ (cH + 1) * T ^ a) ^ 20 ≤ ((β * T) ^ (aH + 2 * a)) ^ 20 := by gcongr
      _ = (β * T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ w813904 hc
      _ ≤ Λ := hΛ

theorem w767409 {T β Λ G e : ℝ} {w189078 w396367 c : ℕ} (w879478 : 100 ≤ T) (w874779 : T ^ c ≤ β)
    (hΛ : (β * T) ^ c ≤ Λ) (hG : T ≤ G) (he0 : 0 < e) (w927028 : (G / e) ^ 20 ≤ Λ) (hee : e ≤ (T ^ (20 * w189078))⁻¹)
    (w223204 : 20 ≤ w396367) (hc : 20 * (w396367 + 20 * w189078) ≤ c) (w148024 : 4 * (20 * w189078 + 20) ≤ c) (w190810 : 1 ≤ w189078) :
    T ^ 20 ≤ max G ((β * T) ^ w396367) ∧ (T ^ (20 * w189078))⁻¹ ≤ 1 / T ^ 20 ∧
      β⁻¹ ≤ ((T ^ (20 * w189078))⁻¹ / T ^ 20) ^ 4 ∧ (max G ((β * T) ^ w396367) / (T ^ (20 * w189078))⁻¹) ^ 20 ≤ Λ := by
  have w857782 : 1 ≤ T := by linarith
  have w404670 : 0 < T := by linarith
  have w195375 : 1 ≤ β := (one_le_pow₀ w857782).trans w874779
  have w813904 : 1 ≤ β * T := by nlinarith
  have w453370 : 0 < T ^ 20 := by positivity
  have w807069 : T ^ 20 ≤ T ^ (20 * w189078) := pow_le_pow_right₀ w857782 (by omega)
  refine ⟨?_, by rw [one_div]; exact inv_anti₀ w453370 w807069, ?_, ?_⟩
  · refine le_max_of_le_right ?_
    calc T ^ 20 ≤ (β * T) ^ 20 := by gcongr; exact le_mul_of_one_le_left w404670.le w195375
      _ ≤ (β * T) ^ w396367 := pow_le_pow_right₀ w813904 w223204
  · have h : ((T ^ (20 * w189078))⁻¹ / T ^ 20) ^ 4 = (T ^ (4 * (20 * w189078 + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ w857782 w148024).trans w874779)
  · rcases le_total G ((β * T) ^ w396367) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : T ^ (20 * w189078) ≤ (β * T) ^ (20 * w189078) := by
        gcongr; exact le_mul_of_one_le_left w404670.le w195375
      calc ((β * T) ^ w396367 * T ^ (20 * w189078)) ^ 20 ≤ ((β * T) ^ w396367 * (β * T) ^ (20 * w189078)) ^ 20 := by gcongr
        _ = (β * T) ^ (20 * (w396367 + 20 * w189078)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ w813904 hc
        _ ≤ Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ w927028
      have w736210 : 0 ≤ G := by linarith
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left w736210 he0 hee) 20

end w883580.Field.v690086.w020183
