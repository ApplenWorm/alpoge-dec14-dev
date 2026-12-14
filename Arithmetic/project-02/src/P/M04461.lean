import P.M22060

noncomputable section

namespace w439130.w893729.v037641

open Module

namespace w946033

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : w626514 K W N)

lemma v391426 (r : ℚ) (D D' : N) : Z.B (r • D) D' = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma v442264 (r : ℚ) (D D' : N) : Z.B D (r • D') = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma w470943 (w512847 : Z.v602443) (Q l : Submodule K W) (hQ : finrank K Q = 2) (hl : l ≤ Q)
    (w239942 : finrank K l = 1) :
    2 * Z.B (Z.c l - (1 / 2 : ℚ) • Z.c Q) (Z.c l - (1 / 2 : ℚ) • Z.c Q) =
      Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2 := by
  have h1 := w512847.step ⊥ l bot_le (by simp [v857391, w239942])
  have h2 := w512847.step l Q hl (by simp [v857391, w239942, hQ]; norm_num)
  rw [w512847.bot.1, w512847.bot.2, sub_zero, sub_zero] at h1
  have hs := w512847.symm (Z.c l) (Z.c Q)
  simp only [map_sub, LinearMap.sub_apply, v391426, v442264] at h2 ⊢
  push_cast
  linarith

lemma v017624 (Q : Submodule K W) (m : ℕ) (hm : 0 < m) (l : Fin m → Submodule K W) :
    (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q =
      ∑ i, (m : ℚ)⁻¹ • (Z.c (l i) - (1 / 2 : ℚ) • Z.c Q) := by
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hm.ne')]
  simp

end w946033

theorem w946033 : w933725 := by
  intro hI K W N _ _ _ _ _ Z w512847 Q a hQ
  obtain ⟨_, _, _, hsum⟩ := hI K W N Z w512847
  have hh : 0 < Z.B Z.H Z.H := w512847.w455305.1
  set h := Z.B Z.H Z.H with w730680
  set T := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c Q) / 2 with hT
  set y := (Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2) / 2 with hy
  set s := Real.sqrt |h * y| with hs
  set R := 2 * |a| + 2 * max T 0 + s with hR
  clear_value R s y T h
  refine ⟨R ^ 2 / h + |T| + |a| + 1, by positivity, ?_⟩
  intro X hX w674471 m hm l hl E hE w466425
  set Y : Fin m → N := fun i => Z.c (l i) - (1 / 2 : ℚ) • Z.c Q with w850221
  clear_value Y
  have w294601 : ∀ i, Z.B (Y i) (Y i) = y := fun i => by
    have := w946033.w470943 Z w512847 Q (l i) hQ (hl i).1 (hl i).2
    simp only [w850221, hy]; linarith
  have w110671 : ∀ i, Z.B Z.H (Y i) ≤ T := fun i => by
    have := w512847.pos (l i)
    simp only [w850221, hT, map_sub, w946033.v442264]; push_cast; linarith
  set D : Fin (m + 1) → N := Fin.cons X (fun i => (m : ℚ)⁻¹ • Y i) with hD
  clear_value D
  have w193190 : E = ∑ j, D j := by
    rw [Fin.sum_univ_succ, hE, add_comm _ X, w946033.v017624 Z Q m hm l]
    simp [hD, w850221]
  obtain ⟨t, w709570⟩ : ∃ t : ℝ, t = (((m : ℚ)⁻¹ : ℚ) : ℝ) := ⟨_, rfl⟩
  have w846707 : 0 ≤ t := by rw [w709570]; positivity
  have htm : t * m = 1 := by
    rw [w709570]; push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hm.ne')
  set S := ∑ i, Z.B Z.H (Y i) with w677583
  clear_value S
  have w815617 : Z.B Z.H E = Z.B Z.H X + t * S := by
    rw [w193190, map_sum, Fin.sum_univ_succ]
    simp only [hD, Fin.cons_zero, Fin.cons_succ, w946033.v442264, w677583, Finset.mul_sum, w709570]
  have w120429 : 0 ≤ Z.B Z.H E := (w512847.w301740 E w466425).2
  have w093696 : |Z.B Z.H X| ≤ |a| := w674471.trans (le_abs_self a)
  have hST : S ≤ m * T := by
    calc S ≤ ∑ _i : Fin m, T := w677583 ▸ Finset.sum_le_sum fun i _ => w110671 i
      _ = m * T := by simp
  set b : Fin (m + 1) → ℝ := Fin.cons |a| (fun i => t * (|Z.B Z.H (Y i)| + s)) with hb
  clear_value b
  have w344415 : s ^ 2 = |h * y| := hs ▸ Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have w619306 : ∀ j, 0 ≤ b j ∧ q Z (D j) ≤ b j ^ 2 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hb, hD, Fin.cons_zero, q]
      refine ⟨abs_nonneg _, ?_⟩
      have : Z.B Z.H X ^ 2 ≤ |a| ^ 2 := by
        rw [← sq_abs (Z.B Z.H X)]; exact pow_le_pow_left₀ (abs_nonneg _) w093696 2
      nlinarith
    · simp only [hb, hD, Fin.cons_succ, q, w946033.v391426, w946033.v442264, w294601]
      rw [← w709570]
      refine ⟨by positivity, ?_⟩
      have h1 := neg_abs_le (h * y)
      have h2 : Z.B Z.H (Y i) ^ 2 = |Z.B Z.H (Y i)| ^ 2 := (sq_abs _).symm
      have h3 : 0 ≤ |Z.B Z.H (Y i)| * s := mul_nonneg (abs_nonneg _) hs0
      have h4 : t ^ 2 * (Z.B Z.H (Y i) ^ 2 - h * y) ≤ t ^ 2 * (|Z.B Z.H (Y i)| + s) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
      nlinarith
  have hq := hsum (m + 1) D b w619306
  rw [← w193190] at hq
  have w139424 : ∑ j, b j = |a| + t * (∑ i, |Z.B Z.H (Y i)|) + t * m * s := by
    rw [Fin.sum_univ_succ]
    simp [hb, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  have habs : ∑ i, |Z.B Z.H (Y i)| ≤ 2 * max T 0 * m - S := by
    calc ∑ i, |Z.B Z.H (Y i)| ≤ ∑ i, (2 * max T 0 - Z.B Z.H (Y i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := w110671 i
          rcases abs_cases (Z.B Z.H (Y i)) with ⟨h5, w911673⟩ | ⟨h5, w911673⟩
          · rw [h5]; have := le_max_left T 0; linarith
          · rw [h5]; have := le_max_right T 0; linarith
      _ = 2 * max T 0 * m - S := by
          rw [Finset.sum_sub_distrib, w677583]; simp; ring
  have htS : -|a| ≤ t * S := by
    have := neg_abs_le (Z.B Z.H X)
    have := le_abs_self (Z.B Z.H X)
    linarith
  have w055743 : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => (w619306 j).1
  have w457901 : ∑ j, b j ≤ R := by
    rw [w139424, htm, one_mul, hR]
    have := mul_le_mul_of_nonneg_left habs w846707
    have h7 : t * (2 * max T 0 * m - S) = 2 * max T 0 * (t * m) - t * S := by ring
    rw [htm] at h7
    linarith
  have w880555 : q Z E ≤ R ^ 2 := hq.trans (pow_le_pow_left₀ w055743 w457901 2)
  have w004449 : -(R ^ 2 / h) ≤ Z.B E E := by
    have key : -R ^ 2 ≤ h * Z.B E E := by
      simp only [q] at w880555
      nlinarith [sq_nonneg (Z.B Z.H E)]
    rw [← neg_div, div_le_iff₀ hh]
    linarith
  have w043364 : 0 ≤ R ^ 2 / h := div_nonneg (sq_nonneg R) hh.le
  have w553500 : 0 ≤ |T| + |a| + 1 := by positivity
  refine ⟨by linarith only [w004449, w553500], ?_⟩
  have w663727 : t * S ≤ T := by
    have := mul_le_mul_of_nonneg_left hST w846707
    have w376869 : t * (m * T) = (t * m) * T := by ring
    rw [w376869, htm, one_mul] at this; exact this
  rw [w815617]
  linarith only [le_abs_self T, w093696, le_abs_self (Z.B Z.H X), w663727, w043364]

end w439130.w893729.v037641
