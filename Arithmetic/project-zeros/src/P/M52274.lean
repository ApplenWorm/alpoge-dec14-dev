module
public import P.M64885

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w210008

open w883580 w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v468098 w920300.w651662

private theorem w751303 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : v599355.w929785 r η k₀ i j k ≤ 1 := by
  unfold v599355.w929785 v599355.v407895
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

private theorem w363501 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.log (μ / h) / η := ⟨_, rfl⟩
  rw [← ht]
  have hc : (((⌈t⌉ - 1 : ℤ)) : ℝ) = (⌈t⌉ : ℝ) - 1 := by push_cast; ring
  have hlt : (⌈t⌉ : ℝ) - 1 < t := by linarith [Int.ceil_lt_add_one t]
  have hle : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
  have hpos : 0 < μ / h := div_pos hμ hh
  have w354342 : Real.exp (t * η) = μ / h := by
    rw [ht, div_mul_cancel₀ _ hη.ne', Real.exp_log hpos]
  rw [hc]
  constructor
  · have h1 : Real.exp (((⌈t⌉ : ℝ) - 1) * η) < Real.exp (t * η) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hη)
    rw [w354342, lt_div_iff₀ hh] at h1
    linarith
  · have h1 : Real.exp (t * η) ≤ Real.exp (((⌈t⌉ : ℝ) - 1 + 1) * η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le)
    rw [w354342, div_le_iff₀ hh] at h1
    linarith

private theorem w031105 {h η μ : ℝ} {ω : w189047} (hoff : ∀ j k, ¬ v599355.w864605 η k → ω j k = 0)
    (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h)) (j : ℕ) :
    ω j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
  apply hoff
  rintro ⟨h1, h2⟩
  obtain ⟨t1, t2⟩ := w363501 hh hη hμ
  apply hout
  have a1 := mul_le_mul_of_nonneg_left h1 hh.le
  have a2 := mul_le_mul_of_nonneg_left h2 hh.le
  constructor <;> linarith

private theorem w994532 {h β : ℝ} {r : ℕ} (l : ℕ) {m : ℝ} (hm : 0 < m) : w614566 h β r 0 0 l m = 0 := by
  unfold w614566
  have hz : max 0 (6 * min (w841399 h * 0) m - 3 * w841399 h * 0 - 2 * m) = (0 : ℝ) := by
    rw [mul_zero, min_eq_left hm.le]
    apply max_eq_left
    linarith
  rw [hz]
  simp

theorem w703381 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {Φ : Type} {w914655 : Φ × Fin (r + 1) → w189047}
    (hN : v037641 h η β r k₀) (hle : ∀ α j k, w914655 α j k ≤ v599355.w929785 r η k₀ α.2 j k)
    (hoff : ∀ α j k, ¬ v599355.w864605 η k → w914655 α j k = 0) (α : Φ × Fin (r + 1)) (l : Fin (w021946 β r + 1))
    (j : ℕ) (μ : ℝ) :
    |((((3 : ℕ) : ℝ≥0) * Real.toNNReal (w841399 h * w288658 β r))⁻¹ : ℝ≥0) *
        (w186447 (w021946 β r) (w841399 h) ((w914655 α).w321324 h η) (w189047.w321324 (fun j k => (r : ℝ≥0) * w914655 α j k) h η) l j μ : ℝ) -
      ((w459410 (β := β) h η w914655 (α, l)).w321324 h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.w890138
  have ha : 0 < w841399 h := by unfold w841399; positivity
  have hρ : (0 : ℝ) ≤ (w288658 β r : ℝ) := Nat.cast_nonneg _
  have w639332 : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (w841399 h * w288658 β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * w841399 h * w288658 β r)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg ha.le hρ)]
    push_cast
    ring
  rw [w639332, inv_mul_eq_div]
  by_cases w660186 : μ ∈ w118222 (w841399 h) ∧ μ ≤ 3 * w841399 h
  · exact w388407 hN (fun j k => (hle α j k).trans (w751303 r η k₀ α.2 j k)) l j w660186.1 w660186.2
  have w770823 : (0.76 : ℝ) = 19 / 25 := by norm_num
  have hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h) := by
    rintro ⟨h1, h2⟩
    apply w660186
    refine ⟨?_, ?_⟩
    · show (0.76 : ℝ) * w841399 h ≤ μ
      rw [w770823, w841399]
      linarith
    · rw [w841399]
      linarith
  have hK : ((w459410 (β := β) h η w914655 (α, l)).w321324 h η j μ : ℝ) = 0 := by
    show ((w982898 h η β r (w914655 α) (fun j k => (r : ℝ≥0) * w914655 α j k) l).w321324 h η j μ : ℝ) = 0
    unfold w189047.w321324
    split_ifs with hμ
    · have h0 := w031105 (hoff α) hh hη hμ hout j
      have hm : 0 < w716089 h η (⌈Real.log (μ / h) / η⌉ - 1) := by unfold w716089; positivity
      simp only [w982898, h0, mul_zero, NNReal.coe_zero]
      rw [w994532 _ hm]
      simp
    · simp
  have hT : (w186447 (w021946 β r) (w841399 h) ((w914655 α).w321324 h η) (w189047.w321324 (fun j k => (r : ℝ≥0) * w914655 α j k) h η) l j μ : ℝ)
      = 0 := by
    by_cases hs : μ ∈ w118222 (w841399 h)
    · have w434817 : 3 * w841399 h < μ := by
        by_contra hc
        exact w660186 ⟨hs, not_lt.mp hc⟩
      have hμ : 0 < μ := by linarith
      have h0 : (w914655 α).w321324 h η j μ = 0 := by
        unfold w189047.w321324
        rw [if_pos hμ]
        exact w031105 (hoff α) hh hη hμ hout j
      have w918091 : w189047.w321324 (fun j k => (r : ℝ≥0) * w914655 α j k) h η j μ = 0 := by
        unfold w189047.w321324
        rw [if_pos hμ]
        simp only [w031105 (hoff α) hh hη hμ hout j, mul_zero]
      have hg : w721260 (w841399 h) ((w914655 α).w321324 h η) j μ = 0 := by
        unfold w721260
        rw [h0, NNReal.coe_zero, mul_zero, min_eq_left hμ.le]
        apply max_eq_left
        linarith
      simp only [w186447, Set.indicator_of_mem hs]
      rw [NNReal.coe_eq_zero, Real.toNNReal_eq_zero, hg, h0, w918091]
      simp
    · simp [w186447, Set.indicator, hs]
  rw [hT, hK, zero_div, sub_zero, abs_zero]
  linarith

end w920300.v468098.w210008
