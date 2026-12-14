module
public import P.M52928

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace w597998

theorem w849958 (hN : v037641 h η β r k₀) {k : ℤ} (hk : w185362 h η β k) :
    (0 ≤ k ∧ k < w517947 η) ∧ v599355.w314079 η β k := by
  have hh := hN.h_pos; have hη := hN.w890138; have hβ := hN.w751549; have hβ' := hN.w496059
  obtain ⟨h1, h2⟩ := hk
  unfold w841399 at h1 h2
  unfold w716089 at h2
  have e0 : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by linarith)
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
  · by_contra hc
    push_neg at hc
    have hk : (k : ℝ) ≤ 0 := by exact_mod_cast hc.le
    have : Real.exp (k * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg hk hη.le)
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := by rw [lt_div_iff₀ hη]; exact h3
    unfold w517947
    rw [Int.lt_ceil]
    linarith

theorem w948354 (hN : v037641 h η β r k₀) {k : ℤ} (hk : ¬w185362 h η β k) {l : ℕ} {b : ℝ} (w055743 : 0 ≤ b)
    (hb1 : b ≤ 1) : w614566 h β r b (r * b) l (w716089 h η k) ≤ w536569 β r := by
  have hh := hN.h_pos; have hr := hN.w879364; have hβ := hN.w751549; have hβ' := hN.w496059
  have hη := hN.w890138; have w018422 := hN.w551512
  have ha := w787894 hh
  have hρ := w358467 (β := β) hr
  have hD : 0 < 3 * w841399 h * (w288658 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have w221876 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have w599816 : 60 * (r : ℝ) ≤ β * w021946 β r := by
    have := Nat.le_ceil (60 * (r : ℝ) / β)
    rw [div_le_iff₀ hβ] at this
    unfold w021946
    linarith
  have hab : w841399 h * b ≤ w841399 h := mul_le_of_le_one_right ha.le hb1
  have hm1 := min_le_left (w841399 h * b) (w716089 h η k)
  have w304552 := min_le_right (w841399 h * b) (w716089 h η k)
  have w869464 : 6 * min (w841399 h * b) (w716089 h η k) - 2 * w716089 h η k ≤ 4 * w841399 h - 2 * w841399 h * β := by
    unfold w185362 at hk
    rcases not_and_or.1 hk with w800715 | w539582
    · push_neg at w800715
      have w354342 : Real.exp η ≤ 1 + 2 * η := by
        have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
        rw [abs_of_pos hη] at this
        linarith [le_abs_self (Real.exp η - 1)]
      have hμ1 : w716089 h η k ≤ h * Real.exp (k * η) * (1 + 2 * η) := by
        unfold w716089
        rw [show ((k : ℝ) + 1) * η = k * η + η by ring, Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left w354342 (mul_pos hh (Real.exp_pos _)).le
      have w989617 : h * Real.exp (k * η) * (1 + 2 * η) ≤ w841399 h * (1 - β) * (1 + 2 * η) :=
        mul_le_mul_of_nonneg_right w800715.le (by linarith)
      have e1 := mul_le_mul_of_nonneg_left w018422 ha.le
      have e2 : 0 ≤ w841399 h * β * η := mul_nonneg (mul_nonneg ha.le hβ.le) hη.le
      nlinarith [mul_nonneg ha.le hβ.le]
    · push_neg at w539582
      linarith
  have w036682 : 3 * w841399 h * b + max 0 (6 * min (w841399 h * b) (w716089 h η k) - 3 * w841399 h * b - 2 * w716089 h η k) ≤
      4 * w841399 h - 2 * w841399 h * β := by
    have := mul_le_mul_of_nonneg_left hβ' ha.le
    rcases le_total 0 (6 * min (w841399 h * b) (w716089 h η k) - 3 * w841399 h * b - 2 * w716089 h η k) with hc | hc
    · rw [max_eq_right hc]; linarith
    · rw [max_eq_left hc]; linarith
  have w404670 := le_max_left (0 : ℝ) (6 * min (w841399 h * b) (w716089 h η k) - 3 * w841399 h * b - 2 * w716089 h η k)
  unfold w614566 w536569
  rw [div_le_div_iff₀ hD (by linarith)]
  generalize max 0 (6 * min (w841399 h * b) (w716089 h η k) - 3 * w841399 h * b - 2 * w716089 h η k) = T at w036682 w404670 ⊢
  have e1 : T * ((w021946 β r : ℝ) / 2 - l) ≤ T * ((w021946 β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) w404670
  have e2 : (w021946 β r : ℝ) / 2 * (3 * w841399 h * b + T) ≤ (w021946 β r : ℝ) / 2 * (4 * w841399 h - 2 * w841399 h * β) :=
    mul_le_mul_of_nonneg_left w036682 (by linarith)
  have w694113 : w841399 h * r * b ≤ w841399 h * r := mul_le_of_le_one_right (mul_nonneg ha.le hr0) hb1
  have w033666 : w841399 h * (60 * r) ≤ w841399 h * (β * w021946 β r) := mul_le_mul_of_nonneg_left w599816 ha.le
  have w574061 : 0 ≤ w841399 h * β * w021946 β r := mul_nonneg (mul_nonneg ha.le hβ.le) w221876
  have hN' : 3 * w841399 h * (r * b + w021946 β r * b / 2) + T * ((w021946 β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * w021946 β r * w841399 h := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hN' (by positivity : (0 : ℝ) ≤ 3 * w288658 β r)]

theorem w687126 (hN : v037641 h η β r k₀) :
    Real.toNNReal ((2 - 4 / 5 * β) * w021946 β r / (3 * w288658 β r)) ≤ 1 := by
  have hρ := w358467 (β := β) hN.w879364
  have w194284 : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have w221876 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have w668084 := mul_nonneg hN.w751549.le w221876
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal ((div_le_one (by linarith)).2 (by rw [w194284]; linarith))
    _ = 1 := Real.toNNReal_one

theorem w852746 (hN : v037641 h η β r k₀) :
    (2 - 4 / 5 * β) * w021946 β r / (3 * w288658 β r) ≤ w536569 β r := by
  have w668084 := mul_nonneg hN.w751549.le (Nat.cast_nonneg (α := ℝ) (w021946 β r))
  unfold w536569
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem w872220 (hN : v037641 h η β r k₀) (i : ℕ) : (v599355.w929785 r η k₀ i).v364617 r k₀ (w517947 η) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.w879364; omega)
  have hE : (0 : ℤ) ≤ w517947 η := by
    unfold w517947
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.w890138.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [v599355.w929785, v599355.v407895]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [v599355.w929785, v599355.v407895]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have w693883 : (r : ℝ) ≤ j := by exact_mod_cast hj
    have w802658 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [v599355.w929785, v599355.v407895]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [v599355.w929785] at w713276
    split_ifs at w713276 with h1 h2 h3
    all_goals first
      | exact absurd rfl w713276
      | exact ⟨le_trans hN.w721048 h1.1, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

theorem w630498 (hh : 0 < h) (hr : 1 ≤ r) (b μ : ℝ) :
    ∑ l : Fin (w021946 β r + 1), w614566 h β r b (r * b) l μ =
      ∑ l : Fin (w021946 β r + 1), ((w021946 β r : ℝ) - (l : ℕ) + r) / w288658 β r * b := by
  have ha := (w787894 hh).ne'
  have hρ := (w358467 (β := β) hr).ne'
  have hs : ∑ l : Fin (w021946 β r + 1), ((w021946 β r : ℝ) / 2 - (l : ℕ)) = 0 := by
    have hG := Finset.sum_range_id_mul_two (w021946 β r + 1)
    rw [Nat.add_sub_cancel] at hG
    have hF := Fin.sum_univ_eq_sum_range (fun l => (l : ℝ)) (w021946 β r + 1)
    have hG' : (∑ l : Fin (w021946 β r + 1), ((l : ℕ) : ℝ)) * 2 = ((w021946 β r : ℝ) + 1) * w021946 β r := by
      rw [hF]
      have hc := congrArg (Nat.cast (R := ℝ)) hG
      push_cast at hc
      linear_combination hc
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  simp only [w614566]
  generalize max 0 (6 * min (w841399 h * b) μ - 3 * w841399 h * b - 2 * μ) = T
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc _ = ∑ l : Fin (w021946 β r + 1),
        (T / (3 * w841399 h * w288658 β r) - b / w288658 β r) * ((w021946 β r : ℝ) / 2 - (l : ℕ)) :=
        Finset.sum_congr rfl fun l _ => by field_simp; ring
    _ = 0 := by rw [← Finset.mul_sum, hs, mul_zero]

end w597998

end w920300.v468098

