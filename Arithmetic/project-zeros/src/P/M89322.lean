module
public import P.M19241

@[expose] public section

noncomputable section
namespace w883580.w648824

theorem w138948 {t lam : ℝ} (ht : 0 < t) (w326185 : t ≤ lam) (μ : ℝ) : w464261 t lam μ ≤ 1 := by
  unfold w464261
  have hl : 0 < lam := ht.trans_le w326185
  rcases le_or_gt 0 μ with hμ | hμ
  · have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have hinv : 1 / lam ≤ 1 / t := one_div_le_one_div_of_le ht w326185
    have hm : μ * (1 / t) ≤ μ * (1 / lam) := mul_le_mul_of_nonpos_left hinv hμ.le
    have e1 : μ / t = μ * (1 / t) := by ring
    have e2 : 2 * μ / lam = 2 * (μ * (1 / lam)) := by ring
    linarith

private theorem w912864 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 - a / b ≤ Real.log b - Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h
  exact h

private theorem w198770 {t lam μ μ' : ℝ} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (w464261 t lam μ') 0 - max (w464261 t lam μ) 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' : 0 < μ' := hμ.trans_le hle
  have hL : 0 ≤ Real.log μ' - Real.log μ := sub_nonneg.2 (Real.log_le_log hμ hle)
  have w159613 : min 1 (μ' / t) - min 1 (μ / t) ≤ Real.log μ' - Real.log μ := by
    rcases le_or_gt t μ with htμ | htμ
    · have h1 : min 1 (μ / t) = 1 := min_eq_left ((one_le_div ht).2 htμ)
      have h2 : min 1 (μ' / t) ≤ 1 := min_le_left _ _
      linarith
    · have hμt : min 1 (μ / t) = μ / t := min_eq_right ((div_le_one ht).2 htμ.le)
      set b := min t μ' with hb
      have w055743 : 0 < b := lt_min ht hμ'
      have hbt : b ≤ t := min_le_left _ _
      have w112013 : b ≤ μ' := min_le_right _ _
      have w611074 : μ ≤ b := le_min htμ.le hle
      have hbe : min 1 (μ' / t) = b / t := by
        rcases le_total t μ' with h | h
        · rw [min_eq_left ((one_le_div ht).2 h), hb, min_eq_left h, div_self ht.ne']
        · rw [min_eq_right ((div_le_one ht).2 h), hb, min_eq_right h]
      rw [hbe, hμt]
      have w456038 : b / t - μ / t ≤ 1 - μ / b := by
        rw [← sub_div, one_sub_div w055743.ne']
        exact div_le_div_of_nonneg_left (sub_nonneg.2 w611074) w055743 hbt
      have w475049 := w912864 hμ w055743
      have w303567 : Real.log b ≤ Real.log μ' := Real.log_le_log w055743 w112013
      linarith
  have hg : w464261 t lam μ' - w464261 t lam μ ≤ 2 * (min 1 (μ' / t) - min 1 (μ / t)) - 2 * (μ' - μ) / lam := by
    unfold w464261; ring_nf; linarith
  have hm := max_sub_max_le_max (w464261 t lam μ') 0 (w464261 t lam μ) 0
  rw [sub_zero] at hm
  have hq : 0 ≤ 2 * (μ' - μ) / lam := div_nonneg (by linarith) hl.le
  have h1 : w464261 t lam μ' - w464261 t lam μ ≤ 2 * (Real.log μ' - Real.log μ) := by linarith
  exact hm.trans (max_le h1 (by linarith))

private theorem w882628 {t lam μ μ' : ℝ} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (w464261 t lam μ) 0 - max (w464261 t lam μ') 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' : 0 < μ' := hμ.trans_le hle
  have hL : 0 ≤ Real.log μ' - Real.log μ := sub_nonneg.2 (Real.log_le_log hμ hle)
  rcases le_or_gt (w464261 t lam μ) 0 with hg | hg
  · rw [max_eq_right hg]
    have : 0 ≤ max (w464261 t lam μ') 0 := le_max_right _ _
    linarith
  rw [max_eq_left hg.le]
  have w295639 : min 1 (μ / t) ≤ min 1 (μ' / t) := min_le_min_left _ (div_le_div_of_nonneg_right hle ht.le)
  have hdiff : w464261 t lam μ - w464261 t lam μ' ≤ 2 * (μ' - μ) / lam := by
    have e : 2 * (μ' - μ) / lam = 2 * μ' / lam - 2 * μ / lam := by ring
    unfold w464261
    linarith
  have htop : w464261 t lam μ ≤ 1 - 2 * μ / lam := by
    unfold w464261
    have : min 1 (μ / t) ≤ 1 := min_le_left _ _
    linarith
  have w978027 : w464261 t lam μ' ≤ max (w464261 t lam μ') 0 := le_max_left _ _
  have w704089 : 0 ≤ max (w464261 t lam μ') 0 := le_max_right _ _
  rcases le_or_gt μ' lam with w353163 | w353163
  · have w456038 : (μ' - μ) / lam ≤ 1 - μ / μ' := by
      rw [one_sub_div hμ'.ne']
      exact div_le_div_of_nonneg_left (by linarith) hμ' w353163
    have w475049 := w912864 hμ hμ'
    have e : 2 * (μ' - μ) / lam = 2 * ((μ' - μ) / lam) := by ring
    linarith
  · have w475049 := w912864 hμ hl
    have w303567 : Real.log lam ≤ Real.log μ' := Real.log_le_log hl w353163.le
    have e : 2 * μ / lam = 2 * (μ / lam) := by ring
    have hs : 0 ≤ μ / lam := div_nonneg hμ.le hl.le
    linarith

theorem w518175 {t lam : ℝ} (ht : 0 < t) (w326185 : t ≤ lam) {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ') :
    |max (w464261 t lam μ) 0 - max (w464261 t lam μ') 0| ≤ 2 * |Real.log μ - Real.log μ'| := by
  have hl : 0 < lam := ht.trans_le w326185
  wlog hle : μ ≤ μ' generalizing μ μ'
  · rw [abs_sub_comm, abs_sub_comm (Real.log μ)]
    exact this hμ' hμ (not_le.1 hle).le
  have hL : Real.log μ ≤ Real.log μ' := Real.log_le_log hμ hle
  rw [abs_sub_comm (Real.log μ), abs_of_nonneg (sub_nonneg.2 hL), abs_le]
  constructor
  · have := w198770 ht hl hμ hle
    linarith
  · exact w882628 ht hl hμ hle

end w883580.w648824
