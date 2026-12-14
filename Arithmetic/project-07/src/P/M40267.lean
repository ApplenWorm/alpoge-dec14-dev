module
public import P.M99718

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

theorem w443781 : w126154 := by
  intro F _ _ w a b x y hE hx hy hd
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : (3 * x ^ 2 + a) / 2 ≠ 0 := div_ne_zero hd h2
  have w879890 : ∀ u v : F, w (u - v) ≤ w u + w v := fun u v => by
    simpa [sub_eq_add_neg] using w.add_le u (-v)
  refine ⟨fun μ hA hB hC => ?_, fun hna w911673 ha hb hx1 hΔ => ?_⟩
  · have hμ : 0 ≤ μ := (w.nonneg _).trans hA
    have e1 : 3 * x = (3 * x ^ 2 + a) / 2 / y * (3 * x * y / ((3 * x ^ 2 + a) / 2)) := by
      field_simp
    have e2 : 3 * y = 3 * x * (y / x) := by field_simp
    have w694113 : 3 * a = 2 * (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) - (3 * x) ^ 2 := by
      field_simp
      ring
    have w033666 : 27 * b = 3 * (3 * y) ^ 2 - (3 * x) ^ 3 - 3 * (3 * a) * (3 * x) := by
      linear_combination -27 * hE
    have w247127 : w (3 * x) ≤ μ ^ 2 := by
      rw [e1, map_mul, show μ ^ 2 = μ * μ by ring]
      exact mul_le_mul hB hC (w.nonneg _) hμ
    have w961203 : w (3 * y) ≤ μ ^ 3 := by
      rw [e2, map_mul, show μ ^ 3 = μ ^ 2 * μ by ring]
      exact mul_le_mul w247127 hA (w.nonneg _) (by positivity)
    have w745381 : w (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) ≤ μ ^ 4 := by
      rw [map_mul, map_mul, show μ ^ 4 = μ ^ 2 * μ * μ by ring]
      exact mul_le_mul (mul_le_mul w247127 hA (w.nonneg _) (by positivity)) hB (w.nonneg _) (by positivity)
    have w911875 : w ((3 * x) ^ 2) ≤ μ ^ 4 := by
      rw [map_pow, show μ ^ 4 = (μ ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) w247127 2
    have w331503 : w ((3 * x) ^ 3) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 2) ^ 3 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) w247127 3
    have w002347 : w ((3 * y) ^ 2) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 3) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) w961203 2
    have w600367 : w (2 : F) ≤ 2 := by
      have := w.add_le (1 : F) 1
      rw [one_add_one_eq_two, map_one] at this
      linarith
    have w637054 : w (3 : F) ≤ 3 := by
      have := w.add_le (2 : F) 1
      rw [show (2 : F) + 1 = 3 by norm_num, map_one] at this
      linarith
    have w354588 : w (3 * a) ≤ 3 * μ ^ 4 := by
      rw [w694113]
      refine (w879890 _ _).trans ?_
      rw [map_mul]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
    have w685597 : 0 ≤ μ ^ 4 := by positivity
    have w989617 : 0 ≤ μ ^ 2 := by positivity
    refine ⟨⟨by push_cast; linarith, fun _ => w247127⟩, ⟨by push_cast; exact w354588, fun hna => ?_⟩, ⟨?_, fun hna => ?_⟩⟩
    · have w187560 : w (2 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
      rw [w694113, sub_eq_add_neg]
      refine (hna _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
      · rwa [map_neg_eq_map]
    · have w823203 : w (3 * (3 * a) * (3 * x)) ≤ 3 * (3 * μ ^ 4) * μ ^ 2 := by
        rw [map_mul, map_mul]
        exact mul_le_mul (mul_le_mul w637054 w354588 (w.nonneg _) (by norm_num)) w247127 (w.nonneg _) (by positivity)
      have t1 : w (3 * (3 * y) ^ 2) ≤ 3 * μ ^ 6 := by
        rw [map_mul]
        exact mul_le_mul w637054 w002347 (w.nonneg _) (by norm_num)
      rw [w033666]
      push_cast
      have s1 := w879890 (3 * (3 * y) ^ 2 - (3 * x) ^ 3) (3 * (3 * a) * (3 * x))
      have s2 := w879890 (3 * (3 * y) ^ 2) ((3 * x) ^ 3)
      linarith
    · have w850106 : w (3 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 3)
      have w073859 : w (3 * a) ≤ μ ^ 4 := by
        rw [w694113, sub_eq_add_neg]
        have w187560 : w (2 : F) ≤ 1 := by
          exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
        refine (hna _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
        · rwa [map_neg_eq_map]
      have hneg : ∀ u v : F, w (u - v) ≤ max (w u) (w v) := fun u v => by
        rw [sub_eq_add_neg, ← map_neg_eq_map w v]
        exact hna _ _
      rw [w033666]
      refine (hneg _ _).trans (max_le ((hneg _ _).trans (max_le ?_ w331503)) ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (3 : F), w.nonneg ((3 * y) ^ 2)]
      · rw [map_mul, map_mul, show μ ^ 6 = μ ^ 4 * μ ^ 2 by ring]
        rw [mul_assoc]
        exact (mul_le_of_le_one_left (mul_nonneg (w.nonneg _) (w.nonneg _)) w850106).trans
          (mul_le_mul w073859 w247127 (w.nonneg _) (by positivity))
  · have hn : ∀ n : ℕ, w (n : F) ≤ 1 := fun n => hna.apply_natCast_le_one (by simp) (by simp)
    have w081924 : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u + v) ≤ 1 := fun u v hu w573381 =>
      (hna u v).trans (max_le hu w573381)
    have hsub : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u - v) ≤ 1 := fun u v hu w573381 => by
      rw [sub_eq_add_neg]
      exact w081924 _ _ hu (by rwa [map_neg_eq_map])
    have hmul : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u * v) ≤ 1 := fun u v hu w573381 => by
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.nonneg _) hu).trans w573381
    have w462571 : ∀ (u : F) (k : ℕ), w u ≤ 1 → w (u ^ k) ≤ 1 := fun u k hu => by
      rw [map_pow]
      exact pow_le_one₀ (w.nonneg _) hu
    have w074350 : w (3 : F) ≤ 1 := by exact_mod_cast hn 3
    have w809400 : w (4 : F) ≤ 1 := by exact_mod_cast hn 4
    have w539055 : w (6 : F) ≤ 1 := by exact_mod_cast hn 6
    have w211120 : w (9 : F) ≤ 1 := by exact_mod_cast hn 9
    have w392297 : w (18 : F) ≤ 1 := by exact_mod_cast hn 18
    have w207607 : w (27 : F) ≤ 1 := by exact_mod_cast hn 27
    have w187560 : w (2 : F) = 1 := by
      have h2' : w (2 : F) ≤ 1 := by exact_mod_cast hn 2
      have h23 : w (2 : F) * w 3 = 1 := by
        rw [← map_mul, show (2 : F) * 3 = 6 by norm_num, w911673]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 : F)]
    have unit : ∀ u : F, w u < 1 → w (u + 1) = 1 := fun u hu => by
      have := IsNonarchimedean.add_eq_right_of_lt (f_neg := fun c => map_neg_eq_map w c)
        (h_lt := (show w u < w 1 by rwa [map_one])) (hna := hna)
      rwa [map_one] at this
    have hwy : w y ≤ 1 := by
      have h : w (y ^ 2) ≤ 1 := by
        rw [hE]
        exact w081924 _ _ (w081924 _ _ (w462571 _ _ hx1) (hmul _ _ ha hx1)) hb
      rw [map_pow] at h
      nlinarith [w.nonneg y]
    have hwf : w (3 * x ^ 2 + a) ≤ 1 := w081924 _ _ (hmul _ _ w074350 (w462571 _ _ hx1)) ha
    by_cases hy1 : w y = 1
    · refine Or.inl ⟨hy1, ?_⟩
      rcases hx1.lt_or_eq with hlt | heq
      · exact Or.inr (unit x hlt)
      · exact Or.inl heq
    · have hylt : w y < 1 := lt_of_le_of_ne hwy hy1
      have hf : w (3 * x ^ 2 + a) = 1 := by
        by_contra w713276
        have hflt : w (3 * x ^ 2 + a) < 1 := lt_of_le_of_ne hwf w713276
        have w759487 : 4 * a ^ 3 + 27 * b ^ 2 =
            (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) * (3 * x ^ 2 + a) - (18 * a * x - 27 * b) * y ^ 2 := by
          linear_combination (18 * a * x - 27 * b) * hE
        have w467260 : w (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) ≤ 1 :=
          hsub _ _ (w081924 _ _ (hmul _ _ w809400 (w462571 _ _ ha)) (hmul _ _ (hmul _ _ w539055 ha) (w462571 _ _ hx1)))
            (hmul _ _ (hmul _ _ w211120 hb) hx1)
        have w963894 : w (18 * a * x - 27 * b) ≤ 1 :=
          hsub _ _ (hmul _ _ (hmul _ _ w392297 ha) hx1) (hmul _ _ w207607 hb)
        have hy2 : w (y ^ 2) < 1 := by
          rw [map_pow]
          nlinarith [w.nonneg y]
        have hlt : w (4 * a ^ 3 + 27 * b ^ 2) < 1 := by
          rw [w759487, sub_eq_add_neg]
          refine (hna _ _).trans_lt (max_lt ?_ ?_)
          · rw [map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) w467260).trans_lt hflt
          · rw [map_neg_eq_map, map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) w963894).trans_lt hy2
        linarith
      refine Or.inr ⟨?_, unit y hylt⟩
      rw [map_div₀, hf, w187560, div_one]

end w387988.Integral
