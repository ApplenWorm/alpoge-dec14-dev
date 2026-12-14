module

public import P.M03453
public import P.M97304
public import P.M26152
public import P.M85479
public import P.M94947
public import P.M62551
public import P.M30227

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w153456

theorem w379509 {t S : ℝ} (ht : 10 ^ 9 ≤ t) (hS : t ^ 8 ≤ S) :
    t ^ 7 * Real.log S ≤ 2 * S := by
  have w846707 : 0 < t := by linarith
  have w764235 : 0 < t ^ 8 := by positivity
  have hS0 : 0 < S := lt_of_lt_of_le w764235 hS
  have hsq : 16 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) w846707.le]; linarith
  have w931515 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have w270896 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt w846707.le]; ring
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt w846707.le
  have w376869 : 8 * Real.log t ≤ t := by nlinarith
  have hsplit : Real.log S = Real.log (S / t ^ 8) + 8 * Real.log t := by
    rw [Real.log_div hS0.ne' w764235.ne', Real.log_pow]; push_cast; ring
  have hq : Real.log (S / t ^ 8) ≤ S / t ^ 8 := by
    have := Real.log_le_sub_one_of_pos (div_pos hS0 w764235); linarith
  have h1 : t ^ 7 * (S / t ^ 8) ≤ S := by
    have e : t ^ 7 * (S / t ^ 8) = S / t := by field_simp
    rw [e]; exact div_le_self hS0.le (by linarith)
  have h2 : t ^ 7 * (8 * Real.log t) ≤ t ^ 8 := by
    have e : t ^ 8 = t ^ 7 * t := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left w376869 (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ t ^ 7)
  rw [hsplit, mul_add]
  linarith

theorem w525989 {a ρ rr R D' o w097933 S₁ δ L P s σ W t : ℝ} (ha : 0 ≤ a) (hρ : ρ = a + 2 * rr)
    (w227885 : 1 ≤ rr) (hR : 0 ≤ R) (hD' : 0 ≤ D') (ho : 0 ≤ o) (hSR : 0 ≤ w097933)
    (w522544 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hP0 : 0 ≤ P) (hK : S₁ * P ≤ 2 * w097933) (hs : 1 ≤ s)
    (w732630 : 0 ≤ σ) (hσ : σ ≤ s * (a + 1)) (ht : 0 ≤ t)
    (w137697 : 10 ^ 12 * ρ * (R + 1 + s * L) * (a + 1) ≤ S₁) (w065424 : ρ * (a + 1) ^ 2 * D' ≤ w097933 / 10 ^ 10)
    (hW : W ≤ a + 1) :
    (a + 1) * (R + 1) ≤ S₁ ∧ (a + 1) * D' + (a + 1) * P ≤ w097933 ∧ ρ ≤ S₁ ∧
    W * D' + (a + 1) * P ≤ w097933 / 10 ^ 9 ∧
    ρ * ((a + 1) * (R + δ)) + δ ≤ 2 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    ρ * (W * D' + (a + 1) * P) + P ≤ w097933 / 10 ^ 10 + 4 * w097933 / 10 ^ 12 ∧ σ ≤ S₁ ∧
    2 * (ρ * (R + 1 + s * L) * (a + 1)) + 20 * (ρ + 1) * σ * (3 * L) + a + 2 ≤
      123 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    123 * (ρ * (R + 1 + s * L) * (a + 1)) ≤ S₁ ∧
    w097933 / 10 ^ 10 + 4 * w097933 / 10 ^ 12 + (a + 2) * P ≤ w097933 / 10 ^ 9 ∧ ρ⁻¹ ≤ S₁ ∧
    ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) + δ ≤ 10 ^ 12 * (R + 1 + s * L) * (a + 1) ∧
    ρ⁻¹ * (w097933 / 10 ^ 10 + 4 * w097933 / 10 ^ 12 + (a + 2) * P) + P ≤ w097933 / 10 ^ 8 ∧
    ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) + δ ≤ 10 ^ 12 * (t * o + δ) := by
  have hsL : 1 ≤ s * L := by nlinarith
  have hB1 : 1 ≤ R + 1 + s * L := by linarith
  have w350689 : 1 ≤ a + 1 := by linarith
  have w337119 : 2 ≤ ρ := by linarith
  have w538380 : a + 2 ≤ ρ := by linarith
  have w401770 : 0 < ρ := by linarith
  have w388336 : 0 ≤ ρ * a := mul_nonneg w401770.le ha
  have hV1 : 2 ≤ ρ * (a + 1) := by linarith
  have pB : 0 ≤ ρ * (a + 1) * (R + 1 + s * L - 1) := mul_nonneg (by linarith) (by linarith)
  have hVU : ρ * (a + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by linarith
  have w361248 : ρ * (a + 1) ≤ S₁ / 10 ^ 12 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have w685455 : ρ * (a + 1) * P ≤ 2 * w097933 / 10 ^ 12 := by
    have h1 := mul_le_mul_of_nonneg_right w361248 hP0
    have h2 : S₁ / 10 ^ 12 * P = S₁ * P / 10 ^ 12 := by ring
    have h3 : S₁ * P / 10 ^ 12 ≤ 2 * w097933 / 10 ^ 12 := div_le_div_of_nonneg_right hK (by norm_num)
    linarith
  have w434204 : 0 ≤ a * P := mul_nonneg ha hP0
  have w745873 : (a + 1) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1) (by linarith : (0:ℝ) ≤ a + 1)) hP0
    linarith
  have w200276 : (a + 1) * D' ≤ ρ * (a + 1) ^ 2 * D' := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - 1) (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) hD')
    linarith
  have w285079 : W * D' ≤ (a + 1) * D' := mul_le_mul_of_nonneg_right hW hD'
  have hc1 : (a + 1) * (R + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have p1 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ ρ - 1))
      (by linarith : (0:ℝ) ≤ R + 1 + s * L)
    have p2 := mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  have w619246 : σ ≤ s * L * (a + 1) := by
    have := mul_le_mul_of_nonneg_left hL (by nlinarith : (0:ℝ) ≤ s * (a + 1)); linarith
  have w519287 : σ * L ≤ (R + 1 + s * L) * (a + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hσ (by linarith : (0:ℝ) ≤ L)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    linarith
  have w674354 : 1 ≤ (R + 1 + s * L) * (a + 1) := one_le_mul_of_one_le_of_one_le hB1 w350689
  have w553526 : σ ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    have p := mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have hE : 20 * (ρ + 1) * σ * (3 * L) ≤ 120 * (ρ * (R + 1 + s * L) * (a + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left w519287 (by linarith : (0:ℝ) ≤ 60 * (ρ + 1))
    have h2 := mul_le_mul_of_nonneg_right (by linarith : ρ + 1 ≤ 2 * ρ)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have w368581 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have w318862 : 0 ≤ ρ⁻¹ := inv_nonneg.2 w401770.le
  have w483428 : (a + 2) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - (a + 2)) hP0; linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (by linarith : R + δ ≤ R + 1) (by linarith : (0:ℝ) ≤ ρ * (a + 1))
    have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1)) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left 
      (by linarith : W * D' + (a + 1) * P ≤ (a + 1) * D' + (a + 1) * P) w401770.le
    have h2 := mul_nonneg (mul_nonneg w401770.le (by linarith : (0:ℝ) ≤ a + 1)) (mul_nonneg ha hD')
    linarith
  · have e : ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) = 123 * ((R + 1 + s * L) * (a + 1)) := by
      field_simp
    rw [e]; linarith
  · have h1 : ρ⁻¹ * (w097933 / 10 ^ 10 + 4 * w097933 / 10 ^ 12 + (a + 2) * P) ≤
        w097933 / 10 ^ 10 + 4 * w097933 / 10 ^ 12 + (a + 2) * P :=
      mul_le_of_le_one_left (by positivity) w368581
    linarith
  · have h1 : ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) ≤ t * o + 8 * δ := by
      rw [inv_mul_le_iff₀ w401770]
      have := mul_le_mul_of_nonneg_right (by linarith : a + 4 ≤ 5 * ρ) w522544
      linarith
    have := mul_nonneg ht ho
    linarith

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w116521 {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)) {R D o w097933 S₁ w480636 z : ℝ}
    (hN : v037641 h η β r k₀) (hr : v477383.w142918 w097933 S₁ w480636) (hy : v542217 y R D o) (hq : Real.log q ≤ z)
    (hz : 1 ≤ z)
    (hS : 10 ^ 12 * w288658 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (w021946 β r + 1) ≤ S₁)
    (hD : w288658 β r * (w021946 β r + 1) ^ 2 * D ≤ w097933 / 10 ^ 10) (i : Fin 3) :
    v542217 (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (w021946 β r + 1))
      (w097933 / 10 ^ 8) (10 ^ 12 * (Real.sqrt (w021946 β r + 1) * o + w480636)) := by
  obtain ⟨X₀, -, -, w640087, -⟩ := w945056 (w502244.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ w640087
  have w221876 : 0 ≤ R := v155653.IsRat.w046131 hy₀
  have w116903 : 0 ≤ o := dist_nonneg.trans hd₀
  have w767815 : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have ha0 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hS₁ := hr.w890057
  have w807230 : 0 < S₁ := by linarith
  have hSR : (100 : ℝ) ≤ w097933 := hr.w414919
  have hL : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le w807230]; have := Real.exp_one_lt_d9; linarith
  have w403464 : 0 ≤ Real.log w097933 := Real.log_nonneg (by linarith)
  have hP0 : 0 ≤ S₁ ^ 6 * Real.log w097933 := by positivity
  have hK : S₁ * (S₁ ^ 6 * Real.log w097933) ≤ 2 * w097933 := by
    have := w379509 hS₁ hr.w252365
    linarith [show S₁ * (S₁ ^ 6 * Real.log w097933) = S₁ ^ 7 * Real.log w097933 by ring]
  have hδ1 := hr.w922889
  have w522544 : 0 < w480636 := lt_of_lt_of_le (by positivity) hr.w458423
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have w229801 : 1 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by nlinarith
  have hs : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) := Real.one_le_sqrt.2 w229801
  have hcard : (Fintype.card (w386538 Φ β r) : ℝ) * z =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((w021946 β r : ℝ) + 1) := by
    simp only [w386538, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (w386538 Φ β r) : ℝ) * z) := by
    rw [Real.one_le_sqrt, hcard]; nlinarith
  have hσ : Real.sqrt ((Fintype.card (w386538 Φ β r) : ℝ) * z) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((w021946 β r : ℝ) + 1) := by
    have e : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((w021946 β r : ℝ) + 1) =
        Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((w021946 β r : ℝ) + 1) ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg ((w021946 β r : ℝ) + 1)), Real.sqrt_sq (by linarith)]
    rw [e, hcard]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  have hW : ∑ l, (w398373 β r l : ℝ) ≤ (w021946 β r : ℝ) + 1 := by
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin (w021946 β r + 1))), (w398373 β r l : ℝ) ≤ 1 := by
      intro l _
      unfold w398373
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
      refine div_le_one_of_le₀ (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
      unfold w288658; omega
    have := Finset.sum_le_card_nsmul _ _ _ h1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hy' : v542217 y R (max D 0) o := w975957 hy le_rfl (le_max_left _ _) le_rfl
  have w008639 : 0 ≤ max D 0 := le_max_right _ _
  have w065424 : (w288658 β r : ℝ) * ((w021946 β r : ℝ) + 1) ^ 2 * max D 0 ≤ w097933 / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0]; simp; positivity
    · rw [max_eq_left hD0]; exact hD
  obtain ⟨c1, c2, w915672, w383179, w550517, w548892, w421463, w858088, w564439, w670335, w903376, f1, f2, w207706⟩ :=
    w525989 (W := ∑ l, (w398373 β r l : ℝ)) (t := Real.sqrt ((w021946 β r : ℝ) + 1)) ha0 w767815 hr1 w221876 w008639
      w116903 (by linarith) w522544.le hδ1 hL hP0 hK hs (Real.sqrt_nonneg _) hσ (Real.sqrt_nonneg _) hS w065424 hW
  have w272845 := mul_le_mul_of_nonneg_left (by linarith : R + w480636 ≤ R + 1)
    (by linarith : (0 : ℝ) ≤ (w021946 β r : ℝ) + 1)
  have h1 := w609563.w732161 (β := β) hr (by linarith [c1]) (by linarith [c2]) hy'
  have h2 := w949402 hr (w288658 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact w915672) (by linarith [c1])
    (by linarith [w383179]) h1
  rw [NNReal.coe_natCast] at h2
  have w957186 := w975957 (R' := 2 * ((w288658 β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) * ((w021946 β r : ℝ) + 1)))
    (D' := w097933 / 10 ^ 10 + 4 * w097933 / 10 ^ 12) h2 (by linarith [w550517])
    (by linarith [w548892]) le_rfl
  have e2 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
  have hH : Real.log (∏ _α : w386538 Φ β r, (q : ℝ)) ≤ (Real.sqrt ((Fintype.card (w386538 Φ β r) : ℝ) * z)) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  have w732630 : 0 < Real.sqrt ((Fintype.card (w386538 Φ β r) : ℝ) * z) := by linarith
  have hlg : 1 + Real.log (Real.sqrt ((Fintype.card (w386538 Φ β r) : ℝ) * z) / w480636) ≤ 3 * Real.log S₁ := by
    rw [Real.log_div w732630.ne' w522544.ne']
    have h1 : Real.log (Real.sqrt ((Fintype.card (w386538 Φ β r) : ℝ) * z)) ≤ Real.log S₁ := Real.log_le_log w732630 w421463
    have h2 : Real.log (1 / S₁) ≤ Real.log w480636 := Real.log_le_log (by positivity) hr.w458423
    rw [one_div, Real.log_inv] at h2
    linarith
  have hm := mul_le_mul_of_nonneg_left hlg
    (by positivity : (0 : ℝ) ≤ 20 * ((w288658 β r : ℝ) + 1) * Real.sqrt ((Fintype.card (w386538 Φ β r) : ℝ) * z))
  have h3 := v173046.w080899 (q := fun _ : w386538 Φ β r => q) (q' := fun _ : w386538 Φ β r => q') hr
    (some (w592841 i)) (2 * r : ℝ≥0) (by rw [e2, ← w767815]; exact w915672) hσ1 w421463 hH
    (by rw [e2, ← w767815]; linarith [w858088, w564439]) (by linarith [w670335]) w957186
  rw [e2, ← w767815] at h3
  have w300559 := w975957 (R' := 123 * ((w288658 β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) *
      ((w021946 β r : ℝ) + 1)))
    (D' := w097933 / 10 ^ 10 + 4 * w097933 / 10 ^ 12 + ((w021946 β r : ℝ) + 2) * (S₁ ^ 6 * Real.log w097933)) h3
    (by linarith [w858088]) (by linarith) le_rfl
  have h4 := w949402 hr ((w288658 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact w903376)
    (by linarith [w564439]) (by linarith [w670335]) w300559
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h4
  exact w975957 h4 (by linarith [f1]) (by linarith [f2]) (by linarith [w207706])

theorem w391010 {w : w883580.w178017} {Γ : Type} [Fintype Γ] [Subsingleton Γ] (F : w889322 w Γ)
    (X : w131897 → Γ) (hX : w369767 X) : F.Y X = 0 := by
  have hm := F.mean X hX
  have hf : v050344 (fun _ : w131897 => ()) (F.Y X) := fun g _ => F.fix X hX g (Subsingleton.elim _ _)
  have h1 : w831599 (fun _ : w131897 => ()) (F.Y X) = F.Y X :=
    w894829.w340780 (w140289 _).1 (w140289 _).2 hf (fun v _ => le_rfl) (w206583 _).ge
  rw [w487753] at h1
  rw [← h1]
  exact (w999140 _).1 (w755866 w.A.prod hm)

theorem w890715 {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [IsEmpty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)) {R D o w097933 S₁ w480636 z : ℝ}
    (hN : v037641 h η β r k₀) (hr : v477383.w142918 w097933 S₁ w480636) (hy : v542217 y R D o)
    (hD : w288658 β r * (w021946 β r + 1) ^ 2 * D ≤ w097933 / 10 ^ 10) (i : Fin 3) :
    v542217 (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (w021946 β r + 1))
      (w097933 / 10 ^ 8) (10 ^ 12 * (Real.sqrt (w021946 β r + 1) * o + w480636)) := by
  obtain ⟨X₀, -, -, w640087, -⟩ := w945056 (w502244.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ w640087
  have w221876 : 0 ≤ R := v155653.IsRat.w046131 hy₀
  have w116903 : 0 ≤ o := dist_nonneg.trans hd₀
  have e0 : y.Y X₀ = 0 := w391010 y X₀ w640087
  intro X hX
  rw [w391010 _ X hX]
  have hA : w.v090508 0 R D o := ⟨y₀, hy₀, by rw [← e0]; exact hd₀⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have ha0 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hρ : (2 : ℝ) ≤ w288658 β r := by
    have : (w288658 β r : ℝ) = w021946 β r + 2 * r := by unfold w288658; push_cast; ring
    linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.w890057])
  have hsL : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) hL
  have hSR : (0 : ℝ) ≤ w097933 := by linarith [hr.w414919]
  refine w178017.v090508.mono _ hA ?_ ?_ ?_
  · have p := mul_nonneg (by linarith : (0 : ℝ) ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) *
      Real.log S₁) ha0
    nlinarith
  · rcases le_total D 0 with hD0 | hD0
    · have : (0 : ℝ) ≤ w097933 / 10 ^ 8 := by positivity
      linarith
    · have h1 : (1 : ℝ) ≤ (w288658 β r : ℝ) * ((w021946 β r : ℝ) + 1) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hD0
      have h3 : w097933 / 10 ^ 10 ≤ w097933 / 10 ^ 8 := by
        apply div_le_div_of_nonneg_left hSR (by norm_num) (by norm_num)
      linarith
  · have ht : 1 ≤ Real.sqrt ((w021946 β r : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    have h1 := mul_le_mul_of_nonneg_right ht w116903
    linarith [hr.w458423, show (0 : ℝ) < 1 / S₁ by have := hr.w890057; positivity]

end w920300.v468098.w153456
