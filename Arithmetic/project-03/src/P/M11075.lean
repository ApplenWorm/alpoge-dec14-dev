module
public import P.M15122
public import P.M02847

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V w439130.V.w618655 w387988.w233111 w387988.w897473

private lemma w660137 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    {n : ℕ} (v : ι → K) (g : Fin n → ι) (k : Fin n) :
    logHeight₁ ((∑ i, v (g i)) / v (g k)) ≤ totalWeight K * Real.log n + logHeight v := by
  rw [logHeight₁_div_eq_logHeight]
  let f : Fin 2 × Fin n → Fin 2 := fun p => if p.1 = 0 ∨ p.2 = k then 1 else 0
  let A : Fin 2 × Fin n → K := ![(0 : K), 1] ∘ f
  have hA : logHeight A ≤ 0 := by
    have h0 : logHeight ![(0 : K), 1] = 0 := by
      rw [logHeight_cons_zero]
      exact logHeight_eq_zero_of_subsingleton _
    simpa [h0] using logHeight_comp_le f ![(0 : K), 1]
  have w908846 : ![∑ i, v (g i), v (g k)] = fun r => ∑ i, A (r, i) * (v ∘ g) i := by
    ext r
    fin_cases r
    · simp [A, f]
    · simp [A, f, apply_ite, Finset.sum_ite_eq']
  rw [w908846]
  refine (logHeight_linearMap_apply_le A (v ∘ g)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  linarith [logHeight_comp_le g v]

private def w516904 : Fin 9 → Fin 7 := ![0, 1, 1, 2, 4, 4, 5, 5, 6]

private lemma w575045 {F : Type} [Field F] [NumberField F] {a b x y : F}
    (hy : y ^ 2 = x ^ 3 + a * x + b) (j : Fin 7) (k : Fin 9) (hk : w516904 k = j) :
    logHeight₁ (y ^ 4 / w496726 a b x j) ≤
      finrank ℚ F * Real.log 9 + logHeight (w496726 a b x) := by
  have hsum : y ^ 4 = ∑ i : Fin 9, w496726 a b x (w516904 i) := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]
    simp [Fin.sum_univ_succ, w496726, w516904]
    ring
  have w895881 : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := w660137 (w496726 a b x) w516904 k
  rw [w895881, hk, ← hsum] at h
  exact_mod_cast h

theorem w666035 : w568987 := by
  intro F _ _ a b x y hy hΔ
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w895881 : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right
      rintro rfl
      exact hΔ (by simp [ha])
    · exact Or.inl ha
  have hw : (![x ^ 6, a ^ 3, b ^ 2] : Fin 3 → F) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h1 h2
    rcases hab with h | h <;> contradiction
  set H := logHeight ![x ^ 6, a ^ 3, b ^ 2] with hH
  set d : ℝ := (finrank ℚ F : ℝ) with w760176
  have hL := w751724 hw
  have w152520 : 0 ≤ H := logHeight_nonneg _
  have ha0 := zero_le_logHeight₁ a
  have w055743 := zero_le_logHeight₁ b
  have hx0 := zero_le_logHeight₁ x
  have hy0 := zero_le_logHeight₁ y
  have w203211 : d * Real.log 2 ≤ d := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    nlinarith
  have w320922 : d * Real.log 9 ≤ 8 * d := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)
    nlinarith
  have w273365 : 6 * logHeight₁ x ≤ H + 3 * logHeight₁ a + 2 * logHeight₁ b := by
    have w911673 : logHeight₁ (x ^ 6) = 6 * logHeight₁ x := by rw [logHeight₁_pow]; norm_num
    have h3 : logHeight₁ (a ^ 3) = 3 * logHeight₁ a := by rw [logHeight₁_pow]; norm_num
    have h2 : logHeight₁ (b ^ 2) = 2 * logHeight₁ b := by rw [logHeight₁_pow]; norm_num
    rcases hab with ha | hb
    · have := w564503 (v := ![x ^ 6, a ^ 3, b ^ 2]) 0 (j := 1) (by simpa using ha)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
    · have := w564503 (v := ![x ^ 6, a ^ 3, b ^ 2]) 0 (j := 2) (by simpa using hb)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
      linarith
  have hy2 : 2 * logHeight₁ y ≤ 2 * d * Real.log 2 + 4 * logHeight₁ x + logHeight₁ a + logHeight₁ b := by
    have h2 : logHeight₁ (y ^ 2) = 2 * logHeight₁ y := by rw [logHeight₁_pow]; norm_num
    have h3 : logHeight₁ (x ^ 3) = 3 * logHeight₁ x := by rw [logHeight₁_pow]; norm_num
    have e1 := logHeight₁_add_le (x ^ 3 + a * x) b
    have e2 := logHeight₁_add_le (x ^ 3) (a * x)
    have w694113 := logHeight₁_mul_le a x
    rw [← hy, h2, w895881] at e1
    rw [w895881, h3] at e2
    linarith
  have w265392 : logHeight₁ ((x / y) ^ 4 * a) ≤ d * Real.log 9 + H := by
    have e : (x / y) ^ 4 * a = (y ^ 4 / w496726 a b x 1)⁻¹ := by
      simp only [w496726]
      simp
      field_simp
    rw [e, logHeight₁_inv]
    have := w575045 hy 1 1 rfl
    linarith
  have w911930 : 2 * logHeight₁ ((x / y) ^ 6 * b) ≤ 3 * (d * Real.log 9 + H) := by
    have e : ((x / y) ^ 6 * b) ^ 2 = ((y ^ 4 / w496726 a b x 0) * (y ^ 4 / w496726 a b x 0) *
        (y ^ 4 / w496726 a b x 6))⁻¹ := by
      simp only [w496726]
      simp
      field_simp
    have h2 : logHeight₁ (((x / y) ^ 6 * b) ^ 2) = 2 * logHeight₁ ((x / y) ^ 6 * b) := by
      rw [logHeight₁_pow]; norm_num
    rw [← h2, e, logHeight₁_inv]
    have m1 := logHeight₁_mul_le ((y ^ 4 / w496726 a b x 0) * (y ^ 4 / w496726 a b x 0))
      (y ^ 4 / w496726 a b x 6)
    have w066881 := logHeight₁_mul_le (y ^ 4 / w496726 a b x 0) (y ^ 4 / w496726 a b x 0)
    have w450000 := w575045 hy 0 0 rfl
    have w629055 := w575045 hy 6 8 rfl
    linarith
  have hW : w557612 a b x = H / (12 * d) := rfl
  simp only [ht, hW]
  constructor
  · rw [← add_div, show (100 : ℝ) * (1 + logHeight₁ a / d + logHeight₁ b / d + H / (12 * d)) =
      100 * (d + logHeight₁ a + logHeight₁ b + H / 12) / d by field_simp]
    gcongr
    linarith
  · rw [← add_div, show (100 : ℝ) * (1 + H / (12 * d)) = 100 * (d + H / 12) / d by field_simp]
    gcongr
    linarith

end w387988.Integral
