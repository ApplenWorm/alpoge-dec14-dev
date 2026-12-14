module

public import P.M26907
public import P.M43910

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w413812

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}

omit [IsGalois ℚ L] in
theorem w160335 (c' : L ≃ₐ[ℚ] L) (P : ℕ) : 0 ≤ w761053 L c' P := by
  unfold w761053
  split_ifs
  · positivity
  · exact le_rfl

omit [IsGalois ℚ L] in
theorem w276443 (c' : L ≃ₐ[ℚ] L) (P : ℕ) : w761053 L c' P ≤ 1 := by
  unfold w761053
  split_ifs
  · by_cases hb : Nat.card {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} = 0
    · rw [hb, Nat.cast_zero, div_zero]
      exact zero_le_one
    · have := Nat.finite_of_card_ne_zero hb
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      have hinj := Nat.card_le_card_of_injective
        (fun (y : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ c' P'}) =>
          (⟨y.1, y.2.1⟩ : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)}))
        (fun y z h => Subtype.ext (by simpa using congrArg Subtype.val h))
      exact_mod_cast hinj
  · exact zero_le_one

theorem w685253 (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) :
    ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * (1 / ((R.L' p).P : ℝ)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
        (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := by
  have h := R.w235113 (fun P _ => 1 / (P : ℝ))
  have h' : ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * (1 / ((R.L' p).P : ℝ)) =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', w761053 L c' P * (1 / (P : ℝ)) := h
  rw [h']
  have hM : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.w639599.pos
  have w260099 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hH : ∑ i ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (i : ℝ)) ≤ 1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := by
    have := harmonic_le_one_add_log (R.q₀ ^ 2)
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  calc ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', w761053 L c' P * (1 / (P : ℝ))
      ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum
        intro P hP
        simp only [Finset.mem_filter, Finset.mem_Iic] at hP
        have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP.2.1.one_lt.le
        have w011886 : Real.log P ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hP.1)
        have hinv : 0 ≤ 1 / (P : ℝ) := by positivity
        have hsum : ∑ c', w761053 L c' P * (1 / (P : ℝ)) ≤
            (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
          calc ∑ c', w761053 L c' P * (1 / (P : ℝ)) ≤ ∑ _c' : L ≃ₐ[ℚ] L, 1 * (1 / (P : ℝ)) :=
                Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_right (w276443 c' P) hinv
            _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
        have w022392 : 0 ≤ ∑ c', w761053 L c' P * (1 / (P : ℝ)) :=
          Finset.sum_nonneg fun c' _ => mul_nonneg (w160335 c' P) hinv
        exact mul_le_mul w011886 hsum w022392 w260099
    _ ≤ ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2),
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          simp only [Finset.mem_filter, Finset.mem_Iic] at hP
          exact Finset.mem_Icc.mpr ⟨hP.2.1.one_lt.le, hP.1⟩
        · intro P _ _
          exact mul_nonneg w260099 (mul_nonneg hG (by positivity))
    _ = Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (P : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg w260099 hG)
    _ = _ := by ring

theorem w858518 (G e x n a₀ w234606 : ℝ) (hG : 0 ≤ G) (he : 0 ≤ e) (hx : 2 ≤ x)
    (hxC : 6912 * G ^ 2 * (1 + e) ^ 2 ≤ x) (w143865 : 0 ≤ n) (hn : n ≤ 2 * x) (w308160 : 0 ≤ w234606)
    (hl : w234606 ≤ 2 * (1 + e) * x) (ha : 0 ≤ a₀) :
    G * w234606 * (1 + w234606) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) ≤ a₀ / (3 * Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have w104336 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx : Real.sqrt x ≤ x := by
    calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_sq hx0.le
  rw [le_div_iff₀ (by positivity)]
  have w239942 : 1 + w234606 ≤ 3 * (1 + e) * x := by nlinarith
  have hA : G * w234606 * (1 + w234606) ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 := by
    have : w234606 * (1 + w234606) ≤ (2 * (1 + e) * x) * (3 * (1 + e) * x) :=
      mul_le_mul hl w239942 (by linarith) (by positivity)
    calc G * w234606 * (1 + w234606) = G * (w234606 * (1 + w234606)) := by ring
      _ ≤ G * ((2 * (1 + e) * x) * (3 * (1 + e) * x)) :=                    mul_le_mul_of_nonneg_left this hG
      _ = 6 * G * (1 + e) ^ 2 * x ^ 2 := by ring
  have w671926 : 0 ≤ G * w234606 * (1 + w234606) := mul_nonneg (mul_nonneg hG w308160) (by linarith)
  have hB : n ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have w221876 : 0 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (sq_nonneg _)) (sq_nonneg _)
  have hAB : G * w234606 * (1 + w234606) * n ^ 2 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) :=
    mul_le_mul hA hB (sq_nonneg n) w221876
  have w472866 : G * w234606 * (1 + w234606) * n ^ 2 * Real.sqrt x ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x :=
    mul_le_mul hAB hsx w104336.le (mul_nonneg w221876 (by positivity))
  have hD : 0 ≤ 288 * G * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) ha) this
  have w273365 : x ^ 6 ≤ x ^ 27 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w890221 : a₀ * (x ^ 6 * (x ^ 27)⁻¹) ≤ a₀ := by
    apply mul_le_of_le_one_right ha
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ w273365 (by positivity)
  have w238005 : 0 ≤ x ^ 5 * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (by positivity) ha) this
  calc G * w234606 * (1 + w234606) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) * (3 * Real.sqrt x)
      = G * w234606 * (1 + w234606) * n ^ 2 * Real.sqrt x * (288 * G * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x * (288 * G * a₀ * (x ^ 27)⁻¹) :=
        mul_le_mul_of_nonneg_right w472866 hD
    _ = (6912 * G ^ 2 * (1 + e) ^ 2) * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ x * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := mul_le_mul_of_nonneg_right hxC w238005
    _ = a₀ * (x ^ 6 * (x ^ 27)⁻¹) := by ring
    _ ≤ a₀ := w890221

theorem w357964 (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (hx : 2 ≤ w231743.x) (p : R.supp) :
    8 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 * (R.L' p).w368455 ((R.L' p).w646443 - (R.L' p).m₁) /
        (R.L' p).P *
      ((((⌈w231743.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).w348346 + 1 / (((R.L' p).N₁ : ℝ) - 1)) ≤
    1 / ((R.L' p).P : ℝ) *
      (96 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 * w231743.a₀ * w231743.x ^ (-27 : ℝ)) := by
  set E := R.L' p with hE
  have hx1 : 1 ≤ w231743.x := by linarith
  have hx0 : 0 < w231743.x := by linarith
  have ha := R.w128842
  have hh : 0 < w231743.h := lt_of_lt_of_le (pow_pos (by linarith [R.w472339]) _) R.w723118
  have ha₀ : 0 < w231743.a₀ := mul_pos hh hx0
  have w460004 : 5 ≤ E.P := E.w982104
  have w094430 : (0 : ℝ) < E.P := by exact_mod_cast (show 0 < E.P by omega)
  have w011886 : 0 < Real.log (E.P : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < E.P by omega))
  have w113729 : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.w484530
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
  have w049318 : (0 : ℝ) < E.m₁ := by exact_mod_cast (show 0 < E.m₁ by have := E.w132638; omega)
  have hη : 0 < E.g.η := by
    rcases lt_or_ge 0 E.g.η with h | h
    · exact h
    · nlinarith [mul_pos (show (0 : ℝ) < E.N₁ by linarith) w049318]
  have w593135 : E.m₁ = ⌈Real.log (E.P : ℝ) * w231743.x ^ (a + 30)⌉₊ := R.w067251 p.1 p.2
  have w929839 : Real.log (E.P : ℝ) * w231743.x ^ (a + 30) ≤ E.m₁ := by
    rw [w593135]; exact Nat.le_ceil _
  have hxa : 0 < w231743.x ^ (a + 30) := Real.rpow_pos_of_pos hx0 _
  have w913184 : (E.N₁ : ℝ) * E.g.η ≤ w231743.x ^ (-(a + 30)) := by
    have h1 : (E.N₁ : ℝ) * E.g.η = Real.log (E.P : ℝ) / E.m₁ := by
      rw [eq_div_iff w049318.ne', ← w113729]; ring
    rw [h1, Real.rpow_neg hx0.le, div_le_iff₀ w049318]
    calc Real.log (E.P : ℝ) = (w231743.x ^ (a + 30))⁻¹ * (Real.log (E.P : ℝ) * w231743.x ^ (a + 30)) := by
          field_simp
      _ ≤ (w231743.x ^ (a + 30))⁻¹ * E.m₁ := mul_le_mul_of_nonneg_left w929839 (inv_nonneg.mpr hxa.le)
  have hlen : E.w348346 ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    nlinarith
  have hlen0 : 0 ≤ E.w348346 := by
    show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
    exact mul_nonneg (by linarith) hη.le
  have hy1 : 1 ≤ w231743.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have hceil : (((⌈w231743.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) ≤ 3 * w231743.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ w231743.x ^ (a + 3) by linarith)
    linarith
  have w728137 : (((⌈w231743.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.w348346 ≤ 3 * w231743.x ^ (-27 : ℝ) := by
    calc (((⌈w231743.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.w348346 ≤ (3 * w231743.x ^ (a + 3)) * w231743.x ^ (-(a + 30)) :=
          mul_le_mul hceil (hlen.trans w913184) hlen0 (by positivity)
      _ = 3 * w231743.x ^ (-27 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hx0]
          congr 2
          ring
  have w737186 : E.N₁ = ⌈w231743.x ^ (2 * (a + 30))⌉₊ := R.w968816 p.1 p.2
  have w389205 : w231743.x ^ (2 * (a + 30)) ≤ E.N₁ := by rw [w737186]; exact Nat.le_ceil _
  have w809874 : w231743.x ^ (28 : ℝ) ≤ w231743.x ^ (2 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have w749582 : w231743.x ^ (28 : ℝ) = w231743.x * w231743.x ^ (27 : ℝ) := by
    rw [show (28 : ℝ) = 1 + 27 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have w038255 : 1 ≤ w231743.x ^ (27 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h2t : 2 * w231743.x ^ (27 : ℝ) ≤ w231743.x * w231743.x ^ (27 : ℝ) := mul_le_mul_of_nonneg_right hx (by linarith)
  have w711494 : w231743.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have h3 : 2 * w231743.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) := by
      calc 2 * w231743.x ^ (27 : ℝ) ≤ w231743.x * w231743.x ^ (27 : ℝ) := h2t
        _ = w231743.x ^ (28 : ℝ) := w749582.symm
        _ ≤ w231743.x ^ (2 * (a + 30)) := w809874
        _ ≤ E.N₁ := w389205
    generalize w231743.x ^ (27 : ℝ) = t at h3 w038255 ⊢
    generalize ((E.N₁ : ℕ) : ℝ) = N at h3 ⊢
    linarith
  have hlast : 1 / ((E.N₁ : ℝ) - 1) ≤ w231743.x ^ (-27 : ℝ) := by
    rw [Real.rpow_neg hx0.le, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) w711494
  have hF : (((⌈w231743.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.w348346 + 1 / ((E.N₁ : ℝ) - 1) ≤ 4 * w231743.x ^ (-27 : ℝ) := by
    linarith
  have hF0 : 0 ≤ (((⌈w231743.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.w348346 + 1 / ((E.N₁ : ℝ) - 1) := by
    have : 0 ≤ 1 / ((E.N₁ : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
    have : 0 ≤ (((⌈w231743.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.w348346 := mul_nonneg (by positivity) hlen0
    linarith
  have w800715 : E.w368455 (E.w646443 - E.m₁) ≤ 3 * w231743.a₀ := by
    have h1 : R.β * Real.exp ((((E.w646443 : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) < w231743.h * w231743.x :=
      R.w183221 p.1 p.2
    have h2 : E.g.β = R.β := R.w174129 p.1 p.2
    have w799057 : E.w368455 (E.w646443 - E.m₁) = E.g.β * Real.exp (((E.w646443 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := rfl
    have w354342 : Real.exp (((E.w646443 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) =
        Real.exp ((((E.w646443 : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) * Real.exp (E.N₁ * E.g.η) := by
      rw [← Real.exp_add, Nat.cast_sub E.w940696]
      congr 1
      ring
    have hB : Real.exp (E.N₁ * E.g.η) ≤ 3 := by
      have w502008 : (E.N₁ : ℝ) * E.g.η ≤ 1 := le_trans E.w530073 (by norm_num)
      calc Real.exp (E.N₁ * E.g.η) ≤ Real.exp 1 := Real.exp_le_exp.mpr w502008
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hB0 := Real.exp_pos ((E.N₁ : ℝ) * E.g.η)
    have w485610 : w231743.a₀ = w231743.h * w231743.x := rfl
    rw [w799057, w354342, h2, w485610, ← mul_assoc]
    nlinarith [mul_pos hh hx0]
  have hK : (0 : ℝ) ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 := by positivity
  calc 8 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 * E.w368455 (E.w646443 - E.m₁) / E.P *
        ((((⌈w231743.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.w348346 + 1 / ((E.N₁ : ℝ) - 1))
      ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 * (3 * w231743.a₀) / E.P * (4 * w231743.x ^ (-27 : ℝ)) := by
        apply mul_le_mul _ hF hF0 (div_nonneg (mul_nonneg hK (by linarith)) w094430.le)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w800715 hK) w094430.le
    _ = 1 / (E.P : ℝ) * (96 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 * w231743.a₀ * w231743.x ^ (-27 : ℝ)) := by
        ring

theorem w927767 (β₀ A a : ℝ) (K₀ Q cH w908345 w402844 w066321 c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      ∑ p ∈ R.w361913, w231743.w.w866283 p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 * (R.L' p).w368455 ((R.L' p).w646443 - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈w231743.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).w348346 + 1 / (((R.L' p).N₁ : ℝ) - 1))) ≤
        w231743.a₀ / (3 * Real.sqrt w231743.x) := by
  refine ⟨max 2 (6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + ((a + 12) * c + 10 * (a + 8))) ^ 2), ?_⟩
  intro w231743 R hx
  set e : ℝ := (a + 12) * c + 10 * (a + 8) with w878028
  have hx2 : 2 ≤ w231743.x := le_trans (le_max_left _ _) hx
  have hxC : 6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + e) ^ 2 ≤ w231743.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < w231743.x := by linarith
  have hx1 : 1 ≤ w231743.x := by linarith
  have ha := R.w128842
  have he : 0 ≤ e := add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg c)) (by linarith)
  have hh : 0 < w231743.h := lt_of_lt_of_le (pow_pos (by linarith [R.w472339]) _) R.w723118
  have ha₀ : 0 ≤ w231743.a₀ := (mul_pos hh hx0).le
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hn : (w231743.sc.n : ℝ) ≤ 2 * w231743.x := by
    have h1 : w231743.sc.n = ⌈w231743.x⌉₊ := w231743.w370779.n_eq
    rw [h1]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have w890949 : (R.q₀ : ℝ) ≤ 2 * w231743.x ^ e := by
    refine R.w993878.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by norm_num))
    have : (cH : ℝ) ≤ c := by exact_mod_cast R.w931760
    rw [w878028]
    nlinarith
  have w190203 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.two_le
  have w142431 : Real.log R.q₀ ≤ (1 + e) * w231743.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * w231743.x ^ e) := Real.log_le_log (by linarith) w890949
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log w231743.x ≤ w231743.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have h4 : e * Real.log w231743.x ≤ e * w231743.x := mul_le_mul_of_nonneg_left h3 he
    nlinarith
  have w104236 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have w996379 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ R.w639599.pos)
  have w952301 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ 2 * (1 + e) * w231743.x := by
    rw [w104236]
    nlinarith
  have w353514 : w231743.x ^ (-27 : ℝ) = (w231743.x ^ 27)⁻¹ := by
    rw [Real.rpow_neg hx0.le]
    norm_cast
  have w819175 : 0 ≤ 96 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (w231743.sc.n : ℝ) ^ 2 * w231743.a₀ * w231743.x ^ (-27 : ℝ) := by
    have : 0 ≤ w231743.x ^ (-27 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
    exact mul_nonneg (mul_nonneg (by positivity) ha₀) this
  calc ∑ p ∈ R.w361913, w231743.w.w866283 p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 * (R.L' p).w368455 ((R.L' p).w646443 - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈w231743.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).w348346 + 1 / (((R.L' p).N₁ : ℝ) - 1)))
      ≤ ∑ p ∈ R.w361913, w231743.w.w866283 p.1 * (1 / ((R.L' p).P : ℝ) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 * w231743.a₀ * w231743.x ^ (-27 : ℝ))) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (w357964 R hx2 p) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ = (∑ p ∈ R.w361913, w231743.w.w866283 p.1 * (1 / ((R.L' p).P : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 * w231743.a₀ * w231743.x ^ (-27 : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (w231743.sc.n : ℝ) ^ 2 * w231743.a₀ * w231743.x ^ (-27 : ℝ)) :=
        mul_le_mul_of_nonneg_right (w685253 R) w819175
    _ ≤ w231743.a₀ / (3 * Real.sqrt w231743.x) := by
        rw [w353514]
        exact w858518 _ _ _ _ _ _ hG he hx2 hxC (Nat.cast_nonneg _) hn w996379 w952301 ha₀

end w920300.w413812
