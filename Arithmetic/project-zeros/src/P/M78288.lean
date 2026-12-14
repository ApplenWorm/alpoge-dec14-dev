module
public import P.M54296
public import P.M53687
import P.M64312

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w947691

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w381262 (w : w883580.w178017) {Γ Γ' : Type} (V : w131897 → Γ) (V' : w131897 → Γ') (hV : Loc V) (hV' : Loc V')
    (hind : Indep V V') {T G : ℝ} (hT : 100 ≤ T) (hG : T ^ 30 ≤ G) (hH : H V ≤ T ^ 2) (w837062 : H V' ≤ T ^ 2)
    (lam : ℝ≥0) (w605702 : (lam : ℝ) ≤ G ^ 3) :
    lam • w851296 w.A.tow058570 V ⊞₂ lam • w851296 w.A.tow058570 V' = lam • w851296 w.A.tow058570 (v908891 V V') ∧
      w.v090508 (w851296 w.A.tow058570 (v908891 V V')) (G / 2) (G ^ 20) (G ^ 4)⁻¹ := by
  have hP := w878789 (W := w.A.tow058570) hind
  refine ⟨?_, ?_⟩
  · rw [hP.1, w658576]
  · have w404670 : (0 : ℝ) < T := by linarith
    have w428469 : (100 : ℝ) ^ 14 ≤ T ^ 14 := pow_le_pow_left₀ (by norm_num) hT 14
    have w313106 : (100 : ℝ) ^ 14 * T ≤ T ^ 15 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right w428469 w404670.le
    have w445103 : T ^ 15 ≤ √G := by
      have h1 : √(T ^ 30) ≤ √G :=     Real.sqrt_le_sqrt hG
      have h2 : √(T ^ 30) = T ^ 15    := by
        rw [show T ^ 30 = (T ^ 15)    ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
      rw [h2] at h1; exact h1
    set s := √G with hs
    have hs0 : 0 < s := by nlinarith
    have w736210 : 0 < G := by
      have := pow_pos w404670 30; linarith
    have w344415 : s ^ 2 = G := Real.sq_sqrt w736210.le
    have hTs : (100 : ℝ) ^ 14 * T     ≤ s := w313106.trans w445103
    have w743664 : 2 * T ≤ G := by nlinarith
    have hL : Loc (v908891 V V') := Loc.v908891 hV hV'
    have hHp : H (v908891 V V') ≤ (2  * T) ^ 2 := by
      have := w011795 hV hV'; nlinarith
    have w522544 : (0 : ℝ) < (G ^ 4)⁻¹ := by positivity
    have hδ1 : (G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
    obtain ⟨y, hy, hd, -⟩ := w254753  w.w727006 hL (σ := 2 * T) (δ := (G ^ 4)⁻¹) (by linarith) w522544 hδ1 hHp
    have w463900 : Real.log (2 * T /  (G ^ 4)⁻¹) ≤ 10 * s := by
      rw [div_inv_eq_mul]
      have h1 : Real.log (2 * T *     G ^ 4) ≤ Real.log (G ^ 5) :=
        Real.log_le_log (by positivity) (by rw [pow_succ' G 4]; exact mul_le_mul_of_nonneg_right w743664 (by positivity))
      have h2 : Real.log (G ^ 5) =    10 * Real.log s := by
        rw [← w344415, ← pow_mul, Real.log_pow]; push_cast; ring
      have h3 : Real.log s ≤ s - 1    := Real.log_le_sub_one_of_pos hs0
      linarith
    have hR : 20 * (2 * T) * (1 +     Real.log (2 * T / (G ^ 4)⁻¹)) ≤ G / 2 := by
      have w857782 : 0 ≤ 40 * T := by linarith
      have h1 : 20 * (2 * T) * (1     + Real.log (2 * T / (G ^ 4)⁻¹)) ≤ 40 * T * (1 + 10 * s) := by
        have := mul_le_mul_of_nonneg_left (add_le_add_left w463900 1) w857782
        linarith
      have hs1 : 1 ≤ s := by nlinarith
      have h2 : 40 * T * (1 + 10 *    s) ≤ s ^ 2 / 2 := by nlinarith
      linarith
    have hB : 2000 * (2 * T + 1) ≤    G ^ 20 := by
      have w417284 : 1 ≤ G := by nlinarith
      have : G ≤ G ^ 20 := le_self_pow₀ w417284 (by norm_num)
      nlinarith
    exact ⟨y, hy.mono hR hB, hd⟩

end w920300.v307400.w947691
