module
public import P.M99718

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

def w496726 {K : Type*} [Field K] (a b x : K) : Fin 7 → K :=
  ![x ^ 6, x ^ 4 * a, x ^ 2 * a ^ 2, a ^ 3, x ^ 3 * b, x * a * b, b ^ 2]

private lemma w838940 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    (v : ι → K) (i j : ι) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![v i, v j] = v ∘ ![i, j] := by
    ext k; fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

lemma w564503 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    {v : ι → K} (i : ι) {j : ι} (hj : v j ≠ 0) : logHeight₁ (v i) ≤ logHeight v + logHeight₁ (v j) := by
  have w573381 : v ≠ 0 := fun h => hj (by simp [h])
  have h2 : (![v j, 1] : Fin 2 → K) ≠ 0 := by
    intro h; simpa using congrFun h 1
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← logHeight_smul_eq_logHeight _ hj,
    ← logHeight_fun_mul_eq w573381 h2]
  have h : v j • ![v i, 1] = (fun p : ι × Fin 2 => v p.1 * ![v j, 1] p.2) ∘ ![(i, 0), (j, 1)] := by
    ext k; fin_cases k <;> simp [mul_comm]
  rw [h]
  exact logHeight_comp_le _ _

lemma w751724 {K : Type*} [Field K] [AdmissibleAbsValues K] {a b x : K}
    (hw : ![x ^ 6, a ^ 3, b ^ 2] ≠ 0) :
    logHeight (w496726 a b x) ≤ logHeight ![x ^ 6, a ^ 3, b ^ 2] := by
  let f : Fin 7 → Fin 6 → Fin 3 := ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1], ![0, 0, 0, 2, 2, 2], ![0, 1, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 2]]
  let S : (Fin 6 → Fin 3) → K := fun I => ∏ k, (fun _ : Fin 6 => ![x ^ 6, a ^ 3, b ^ 2]) k (I k)
  have w462571 : w496726 a b x ^ 6 = S ∘ f := by
    ext i; fin_cases i <;> simp [S, f, w496726, Fin.prod_univ_succ] <;> ring
  have w911673 := logHeight_pow (w496726 a b x) 6
  rw [w462571] at w911673
  have w728137 : logHeight S = ∑ _k : Fin 6, logHeight ![x ^ 6, a ^ 3, b ^ 2] :=
    logHeight_fun_prod_eq (x := fun _ : Fin 6 => ![x ^ 6, a ^ 3, b ^ 2]) fun _ => hw
  have hle := logHeight_comp_le f S
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w728137
  push_cast at w911673 w728137
  linarith

private lemma w944186 {F : Type} [Field F] [NumberField F] {a b x y : F}
    (hy : y ^ 2 = x ^ 3 + a * x + b) (j : Fin 7) :
    logHeight₁ (y ^ 4 / w496726 a b x j) ≤
      finrank ℚ F * Real.log 9 + 9 * logHeight (w496726 a b x) := by
  have hsum : y ^ 4 = ∑ k : Fin 9, w496726 a b x (![0, 1, 1, 2, 4, 4, 5, 5, 6] k) := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]
    simp [Fin.sum_univ_succ, w496726]
    ring
  rw [hsum, Finset.sum_div]
  refine (logHeight₁_sum_le _ _).trans ?_
  have w895881 : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    w838940 (w496726 a b x) (![0, 1, 1, 2, 4, 4, 5, 5, 6] k) j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [w895881, Finset.card_univ, Fintype.card_fin]
  push_cast at h ⊢
  linarith

theorem w342706 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
    y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ht x + ht y ≤ C * (1 + ht a + ht b + w557612 a b x) ∧
        ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + w557612 a b x) := by
  refine ⟨300, by norm_num, fun F _ _ a b x y hy hΔ => ?_⟩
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
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have w320922 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)
    linarith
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
  have w265392 : logHeight₁ ((x / y) ^ 4 * a) ≤ d * Real.log 9 + 9 * H := by
    have e : (x / y) ^ 4 * a = (y ^ 4 / w496726 a b x 1)⁻¹ := by
      simp only [w496726]
      simp
      field_simp
    rw [e, logHeight₁_inv]
    have := w944186 hy 1
    linarith
  have w911930 : 2 * logHeight₁ ((x / y) ^ 6 * b) ≤ 3 * (d * Real.log 9 + 9 * H) := by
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
    have w450000 := w944186 hy 0
    have w629055 := w944186 hy 6
    linarith
  have hy0 := zero_le_logHeight₁ y
  have hW : w557612 a b x = H / (12 * d) := rfl
  simp only [ht, hW]
  constructor
  · rw [← add_div, show (300 : ℝ) * (1 + logHeight₁ a / d + logHeight₁ b / d + H / (12 * d)) =
      300 * (d + logHeight₁ a + logHeight₁ b + H / 12) / d by field_simp]
    gcongr
    nlinarith
  · rw [← add_div, show (300 : ℝ) * (1 + H / (12 * d)) = 300 * (d + H / 12) / d by field_simp]
    gcongr
    nlinarith

end w387988.Integral
