import P.M22060

noncomputable section

namespace w439130.w893729.v037641

open Module

namespace w539433

lemma w422462 (h T d μ η r : ℝ) (hd : 0 ≤ d) (hη : 0 < η)
    (hr : 3 ≤ r) (w592289 : μ * r ≤ d) (hS : h * T ≤ (μ + η) * d) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have h3 : 3 * μ ≤ d := by
    rcases le_or_gt 0 μ with h0 | h0
    · nlinarith
    · linarith
  nlinarith [mul_le_mul_of_nonneg_right h3 hd, mul_nonneg hη.le hd]

lemma w855540 (h T x d μ η : ℝ) (hη : 0 < η) (w387727 : η ≤ 1)
    (hμ : -η ≤ μ) (hx : h * x ≤ η ^ 2) (hS : h * (T - x) ≤ (μ + η) * (d - μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left w387727 hη.le
  nlinarith [sq_nonneg (2 * d - 3 * μ), sq_nonneg μ]

lemma w957875 (h x c2 u μ η : ℝ) (hh : 0 < h) (hη : 0 < η) (hμ : -η ≤ μ)
    (hu : u = μ * 2) (hdisc : h * (2 * x - c2) ≤ η) (hidx : h * c2 ≤ u ^ 2)
    (w618899 : 0 < c2 → 0 ≤ u → 3 * x ≤ c2) :
    h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2 := by
  subst hu
  by_cases hc : 0 < c2
  · by_cases hu0 : 0 ≤ μ * 2
    · have := mul_le_mul_of_nonneg_left (w618899 hc hu0) hh.le
      nlinarith [sq_nonneg η]
    · have hμ0 : μ < 0 := by linarith
      have : μ ^ 2 ≤ η ^ 2 := by nlinarith
      nlinarith
  · have : h * c2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.mp hc)
    nlinarith [sq_nonneg μ, sq_nonneg η]

lemma w381113 (h T x d μ η : ℝ) (hd : 0 ≤ d) (hη : 0 < η) (w387727 : η ≤ 1)
    (hμ : -η ≤ μ) (h3 : 3 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (μ + η) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e1 : η * (-μ) ≤ η * η := mul_le_mul_of_nonneg_left (by linarith) hη.le
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left w387727 hη.le
  have w694113 : 0 ≤ (d - μ) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le hd]

lemma w663805 (h T x d μ η : ℝ) (hη : 0 < η) (w387727 : η ≤ 1)
    (h3 : d < 3 * μ) (h2 : 2 * μ ≤ d) (hx : h * x ≤ 4 * μ ^ 2 / 3 + η / 2 + 2 * η ^ 2)
    (hS : h * (T - x) ≤ (d - 2 * μ) * (d - 2 * μ)) :
    3 * T * h ≤ d ^ 2 + η * (3 * d + 14) := by
  have e2 : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left w387727 hη.le
  have w694113 : 0 ≤ (4 * μ - d) * (d - 2 * μ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hη.le (show 0 ≤ d by linarith)]

end w539433

theorem w539433 : w838271 := by
  intro hI hF hS hP K W N _ _ _ _ _ Z w512847
  have : Module.Finite K W := w512847.fin
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z w512847
  have hh : 0 < Z.B Z.H Z.H := w512847.w455305.1
  have w375690 : ∀ A A' : Submodule K W,
      v201174 Z 0 A A' = Z.B Z.H (Z.c A') - Z.B Z.H (Z.c A) := by
    intro A A'; simp [v201174]
  have hd : 0 ≤ Z.B Z.H (Z.c ⊤) := by
    have := w512847.pos ⊥; rwa [w512847.bot.1, map_zero] at this
  by_cases htop : (⊤ : Submodule K W) = ⊥
  · rw [htop, w512847.bot.1, w512847.bot.2]; simp
  apply le_of_forall_pos_le_add
  intro ε hε
  have w229316 : 0 < 3 * Z.B Z.H (Z.c ⊤) + 14 := by linarith
  obtain ⟨η, hη, w387727, w527560⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) ≤ ε := by
    refine ⟨min 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14)), lt_min one_pos (div_pos hε w229316),
      min_le_left _ _, ?_⟩
    have := min_le_right 1 (ε / (3 * Z.B Z.H (Z.c ⊤) + 14))
    rwa [le_div_iff₀ w229316] at this
  suffices key : 3 * Z.ch ⊤ * Z.B Z.H Z.H ≤ Z.B Z.H (Z.c ⊤) ^ 2 +
      η * (3 * Z.B Z.H (Z.c ⊤) + 14) by linarith
  obtain ⟨A1, μ, hlt, w438016, hμ, w264725, w448920, hdisc⟩ :=
    hF K W N Z w512847 ⊥ (fun e => htop e.symm) η hη
  have hrk : v857391 (⊥ : Submodule K W) A1 = (finrank K A1 : ℝ) := by
    simp [v857391, finrank_bot]
  rw [w375690, w512847.bot.1, map_zero, sub_zero, hrk] at w438016
  simp only [w739387, hrk, w512847.bot.1, w512847.bot.2, sub_zero] at hdisc
  have hr0 : 0 < finrank K A1 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_bot] at this
  have w758511 := w512847.pos A1
  have hidx1 : Z.B Z.H Z.H * Z.B (Z.c A1) (Z.c A1) ≤ Z.B Z.H (Z.c A1) ^ 2 := by
    have := hidx 0 le_rfl (Z.c A1)
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  rcases (by omega : finrank K A1 = 1 ∨ finrank K A1 = 2 ∨ 3 ≤ finrank K A1)
    with hr | hr | hr
  ·
    rw [hr, Nat.cast_one, mul_one] at w438016
    have w424931 := w512847.step ⊥ A1 bot_le (by rw [hrk, hr, Nat.cast_one])
    rw [w512847.bot.1, w512847.bot.2, sub_zero, sub_zero] at w424931
    have w706694 := w512847.line A1 (Z.c A1) hr (by rw [sub_self]; exact w512847.zero)
    have hx : Z.B Z.H Z.H * Z.ch A1 ≤ η ^ 2 := by
      rw [w424931]
      by_cases hc : Z.B (Z.c A1) (Z.c A1) ≤ 0
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le hc, sq_nonneg η]
      · replace hc := not_le.mp hc
        have hf : Z.B Z.f (Z.c A1) ≤ 0 := by
          by_contra hf; replace hf := not_le.mp hf; exact absurd (w706694 hf) (not_le.mpr hc)
        have hu : Z.B Z.H (Z.c A1) < 0 := by
          by_contra hu; replace hu := not_lt.mp hu
          have := hcone Z.H (Z.c A1) hh he hc hu; linarith
        nlinarith
    have hs1 := hS K W N Z w512847 A1 (μ + η) w448920
    rw [w375690, w438016] at hs1
    exact w539433.w855540 _ _ _ _ μ η hη w387727 hμ hx hs1
  ·
    rw [hr, Nat.cast_ofNat] at w438016 hdisc
    have hx := w539433.w957875 _ _ _ _ μ η hh hη hμ w438016 hdisc hidx1
      (hP K W N Z w512847 A1 hr)
    by_cases h3 : 3 * μ ≤ Z.B Z.H (Z.c ⊤)
    · have hs1 := hS K W N Z w512847 A1 (μ + η) w448920
      rw [w375690, w438016, mul_comm μ 2] at hs1
      exact w539433.w381113 _ _ _ _ μ η hd hη w387727 hμ h3 hx hs1
    · replace h3 := not_le.mp h3
      have h2 : 2 * μ ≤ Z.B Z.H (Z.c ⊤) := by linarith
      have hyp : ∀ A'', A1 ≤ A'' →
          v201174 Z 0 A1 A'' ≤ (Z.B Z.H (Z.c ⊤) - 2 * μ) * v857391 A1 A'' := by
        intro A'' w872062
        rw [w375690]
        rcases eq_or_lt_of_le w872062 with heq | hlt'
        · subst heq; simp [v857391]
        · have w888253 := Submodule.finrank_lt_finrank_of_lt hlt'
          have h1 : 1 ≤ v857391 A1 A'' := by
            unfold v857391
            have : (finrank K A1 : ℝ) + 1 ≤ finrank K A'' := by exact_mod_cast w888253
            linarith
          have := w512847.pos A''
          nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
      have hs1 := hS K W N Z w512847 A1 _ hyp
      rw [w375690, w438016, mul_comm μ 2] at hs1
      exact w539433.w663805 _ _ _ _ μ η hη w387727 h3 h2 hx hs1
  ·
    have hs1 := hS K W N Z w512847 ⊥ (μ + η) w264725
    rw [w375690, w512847.bot.1, w512847.bot.2, map_zero, sub_zero, sub_zero] at hs1
    have hr' : (3 : ℝ) ≤ finrank K A1 := by exact_mod_cast hr
    exact w539433.w422462 _ _ _ μ η _ hd hη hr' (w438016 ▸ w758511) hs1

end w439130.w893729.v037641
