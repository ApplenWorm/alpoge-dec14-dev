import P.M22060

noncomputable section

namespace w439130.w893729.v037641

open Module

namespace w284285

variable {N : Type} [AddCommGroup N] [Module ℚ N]

theorem v391426 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B (q • u) v = (q : ℝ) * B u v := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

theorem v442264 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B u (q • v) = (q : ℝ) * B u v := by
  rw [map_smul, Rat.smul_def]

theorem v940944 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ u v, B u v = B v u) (P c D : N) :
    B ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) =
      B P P / 4 + B P c - B P D / 2 + B c c - B c D + B D D / 4 := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, v391426, v442264]
  rw [hs c P, hs D P, hs D c]
  push_cast
  ring

end w284285

theorem w284285 : w355470 := by
  intro hI hS K W N _ _ _ _ _ Z w512847 Q hQ hD w375064
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z w512847
  obtain ⟨C, hC, hSp⟩ := hS K W N Z w512847 Q (Z.B Z.H (Z.c Q)) hQ
  have hh : 0 < Z.B Z.H Z.H := w512847.w455305.1
  by_contra w428842
  have hcon := not_le.mp w428842
  have hix : ∀ P, Z.B Z.H Z.H * Z.B P P ≤ Z.B Z.H P ^ 2 := fun P => by
    simpa using hidx 0 le_rfl P
  have w659552 : 0 < Z.B Z.H (Z.c Q) := by
    rcases w375064.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have := hix (Z.c Q)
      rw [← h1] at this
      linarith only [this, mul_pos hh hD]
  have hadm : ∀ P, Z.w618655 (Z.c Q - P) →
      Z.B Z.H P ≤ Z.B Z.H (Z.c Q) := fun P hP => by
    have := (w512847.w301740 _ hP).2
    simp only [map_sub] at this
    linarith
  obtain ⟨S, hSd⟩ : ∃ S : Set ℝ,
      S = {r | ∃ P, Z.w618655 (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧ r = Z.B P P} := ⟨_, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Z.B Z.H (Z.c Q) ^ 2 / Z.B Z.H Z.H, ?_⟩
    rintro r hr
    rw [hSd] at hr
    obtain ⟨P, hP, w767865, rfl⟩ := hr
    have h1 := hadm P hP
    have h2 := hix P
    rw [le_div_iff₀ hh]
    linarith only [h2, mul_le_mul h1 h1 w767865 w659552.le]
  have w319928 : Z.w618655 (Z.c Q - Z.c Q) := by simpa using w512847.zero
  have w971667 : Z.B (Z.c Q) (Z.c Q) ∈ S := by rw [hSd]; exact ⟨Z.c Q, w319928, w375064, rfl⟩
  have w713276 : S.Nonempty := ⟨_, w971667⟩
  have w445726 : 0 < Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    div_pos (mul_pos hh hD) w659552
  have hg : 0 < 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) := by linarith
  have w821773 : 0 < 3 * (C + 1) := by linarith
  obtain ⟨x, hx0, hxr⟩ := exists_rat_btwn (lt_min (lt_min (div_pos hg w821773)
    (div_pos (by linarith : 0 < 2 * Z.B (Z.c Q) (Z.c Q)) w821773)) (div_pos w445726 hC))
  have hx1 : (x : ℝ) * (3 * (C + 1)) ≤ 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ w821773).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx2 : (x : ℝ) * (3 * (C + 1)) ≤ 2 * Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ w821773).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hx3 : (x : ℝ) * C ≤ Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    (le_div_iff₀ hC).mp (hxr.le.trans (min_le_right _ _))
  have w961844 : (0 : ℚ) < x := by exact_mod_cast hx0
  obtain ⟨P, hP, w767865, w883164, w197634⟩ : ∃ P, Z.w618655 (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧
      Z.B (Z.c Q) (Z.c Q) ≤ Z.B P P ∧ sSup S - (x : ℝ) ^ 2 < Z.B P P := by
    have w783850 : 0 < (x : ℝ) ^ 2 := pow_pos hx0 2
    obtain ⟨r, hr, hlt⟩ :=
      exists_lt_of_lt_csSup w713276 (show sSup S - (x : ℝ) ^ 2 < sSup S by linarith)
    rw [hSd] at hr
    obtain ⟨P0, h0, h1, rfl⟩ := hr
    by_cases hc : Z.B (Z.c Q) (Z.c Q) ≤ Z.B P0 P0
    · exact ⟨P0, h0, h1, hc, hlt⟩
    · exact ⟨Z.c Q, w319928, w375064, le_rfl, by linarith⟩
  have w397016 : 0 < Z.B P P := lt_of_lt_of_le hD w883164
  have w654193 := hadm P hP
  have w002306 := hix P
  have hLP : Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) ≤ Z.B Z.H P := by
    rw [div_le_iff₀ w659552]
    linarith only [w002306, mul_le_mul_of_nonneg_left w654193 w767865, mul_le_mul_of_nonneg_left w883164 hh.le]
  have hfP : 0 < Z.B Z.f P := hcone Z.H P hh he w397016 w767865
  obtain ⟨X, w660390⟩ : ∃ X : N, X = (1 / 6 : ℚ) • P := ⟨_, rfl⟩
  have hfX : 0 < Z.B Z.f X := by
    rw [w660390]; simp only [map_smul, Rat.smul_def]; push_cast; linarith
  have w477127 : Z.B X X = Z.B P P / 36 := by
    rw [w660390]; simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]; push_cast; ring
  have w674471 : Z.B Z.H X = Z.B Z.H P / 6 := by
    rw [w660390]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have w769764 : Z.B P X = Z.B P P / 6 := by
    rw [w660390]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have w402172 : Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X := by rw [w477127]; linarith
  obtain ⟨m, hm, l, hl, hE⟩ := w512847.two Q X hQ hfX w402172
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨X', w827978, w749677, w576347, w334355⟩ : ∃ X' : N, Z.B X' X' = Z.B P P / 36 ∧
      |Z.B Z.H X'| ≤ Z.B Z.H (Z.c Q) ∧ Z.B P X' ≤ Z.B P P / 6 ∧
      Z.w618655 ((m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X') := by
    rcases hE with hE | hE
    · refine ⟨X, w477127, ?_, w769764.le, ?_⟩
      · rw [w674471, abs_le]; constructor <;> linarith
      · have := w512847.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
    · refine ⟨-X, ?_, ?_, ?_, ?_⟩
      · simp only [map_neg, LinearMap.neg_apply, neg_neg]; exact w477127
      · rw [map_neg, w674471, abs_neg, abs_le]; constructor <;> linarith
      · rw [map_neg, w769764]; linarith
      · have := w512847.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
  obtain ⟨E, w426862⟩ : ∃ E : N, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X' :=
    ⟨_, rfl⟩
  rw [← w426862] at w334355
  obtain ⟨w004449, w815617⟩ := hSp X' (by rw [w827978]; positivity) w749677 m hm l hl E w426862 w334355
  have w647901 : Z.B P E = ((m : ℝ))⁻¹ * ∑ i, Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 + Z.B P X' := by
    rw [w426862]; simp only [map_add, map_sub, map_smul, map_sum, Rat.smul_def]; push_cast; ring
  have w514966 : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) ≤ sSup S := by
    apply le_csSup hbdd
    rw [hSd]
    refine ⟨P - x • E, ?_, ?_, rfl⟩
    · have : Z.c Q - (P - x • E) = (Z.c Q - P) + x • E := by abel
      rw [this]; exact w512847.add _ _ hP (w512847.smul _ _ w961844.le w334355)
    · simp only [map_sub, map_smul, Rat.smul_def]
      linarith only [mul_le_mul_of_nonneg_left w815617 hx0.le, hx3, hLP]
  have w354342 : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) =
      Z.B P P - 2 * x * Z.B P E + x ^ 2 * Z.B E E := by
    have := w512847.symm E P
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
    rw [this]; ring
  have key : 0 < (x : ℝ) * (2 * Z.B P E + x * (C + 1)) := by
    linarith only [w354342, w514966, w197634, mul_le_mul_of_nonneg_left w004449 (sq_nonneg (x : ℝ))]
  have w385241 : 0 < 2 * Z.B P E + x * (C + 1) := pos_of_mul_pos_right key hx0.le
  have w670618 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : ∑ _i : Fin m, (Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2) <
      ∑ i, Z.B P (Z.c (l i)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ i, Z.B P (Z.c (l i)) = m * ((m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i))) := by
      field_simp
    rw [this]
    have hlt : Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2 <
        (m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i)) := by
      linarith only [w647901, w385241, w576347]
    exact mul_lt_mul_of_pos_left hlt w670618
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨T, w416322⟩ : ∃ T : N, T = (1 / 2 : ℚ) • P + Z.c (l i) - (1 / 2 : ℚ) • Z.c Q := ⟨_, rfl⟩
  have w737288 : Z.w618655 (Z.c (l i) - T) := by
    have : Z.c (l i) - T = (1 / 2 : ℚ) • (Z.c Q - P) := by rw [w416322, smul_sub]; abel
    rw [this]; exact w512847.smul _ _ (by norm_num) hP
  have h1 := w512847.step ⊥ (l i) bot_le (by rw [v857391, (hl i).2, finrank_bot]; norm_num)
  have h2 := w512847.step (l i) Q (hl i).1 (by rw [v857391, (hl i).2, hQ]; norm_num)
  rw [w512847.bot.1, w512847.bot.2, sub_zero, sub_zero] at h1
  simp only [map_sub, LinearMap.sub_apply] at h2
  have w624511 := w512847.symm (Z.c Q) (Z.c (l i))
  have w414016 : Z.B T T = Z.B P P / 4 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 +
      Z.B (Z.c (l i)) (Z.c (l i)) - Z.B (Z.c (l i)) (Z.c Q) + Z.B (Z.c Q) (Z.c Q) / 4 := by
    rw [w416322, w284285.v940944 Z.B w512847.symm]
  have w790002 : Z.B P T = Z.B P P / 2 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 := by
    rw [w416322]; simp only [map_add, map_sub, map_smul, Rat.smul_def]; push_cast; ring
  have w944431 : 0 < Z.B T T := by rw [w414016]; linarith only [h1, h2, w624511, hi, w883164, hx1]
  have w423080 : 0 ≤ Z.B P T := by rw [w790002]; linarith only [hi, w883164, hx2]
  have w860469 : 0 < Z.B Z.f T := hcone P T w397016 hfP w944431 w423080
  have := w512847.line (l i) T (hl i).2 w737288 w860469
  linarith only [this, w944431]

end w439130.w893729.v037641
