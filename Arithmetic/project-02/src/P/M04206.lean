import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

theorem w571587 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem w713152 {b b' c L h H d r : ℝ} (hb' : 0 ≤ b') (hb1 : b' < 1)
    (w917417 : b ≤ b') (hL : 0 ≤ L) (w546845 : L ≤ (2 * d - 2) * h + d ^ 2) (w110546 : 1 ≤ d) (hdr : d ≤ r)
    (hr : 2 ≤ r) (hh : 0 ≤ h) (w036682 : (2 * r - 2) * h ≤ b * L + c) (w062830 : r * h = d * H)
    (hH : 0 ≤ H) : (1 - b') * H ≤ r * (r ^ 2 + |c|) := by
  have h1 : b * L ≤ b' * L := mul_le_mul_of_nonneg_right w917417 hL
  have h2 : (2 * d - 2) * h ≤ (2 * r - 2) * h := mul_le_mul_of_nonneg_right (by linarith) hh
  have h3 : d ^ 2 ≤ r ^ 2 := by nlinarith
  have h4 : b' * L ≤ b' * ((2 * r - 2) * h + r ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hb'
  have h5 : (1 - b') * ((2 * r - 2) * h) ≤ r ^ 2 + |c| := by
    have : b' * r ^ 2 ≤ r ^ 2 := by nlinarith
    have := le_abs_self c
    nlinarith
  have w911673 : H ≤ r * h := by rw [w062830]; nlinarith
  have h7 : r * h ≤ (2 * r - 2) * h * r := by nlinarith
  have hpos : 0 ≤ 1 - b' := by linarith
  calc (1 - b') * H ≤ (1 - b') * (r * h) := mul_le_mul_of_nonneg_left w911673 hpos
    _ ≤ (1 - b') * ((2 * r - 2) * h * r) := mul_le_mul_of_nonneg_left h7 hpos
    _ = r * ((1 - b') * ((2 * r - 2) * h)) := by ring
    _ ≤ r * (r ^ 2 + |c|) := mul_le_mul_of_nonneg_left h5 (by linarith)

theorem w759062 (fix : w496845) (w511153 : v665085) (w384631 : w279138)
    (w645499 : w400415) (w231040 : w476367) (w716912 : w751009) {a b B : ℝ} (hb : b < 1) :
    ¬ w308967 2 2 a b B := by
  intro hF
  obtain ⟨c, hc⟩ := fix 1 2 (X ^ 6 - 2) 6 a b B (by norm_num) w511153.1 hF
  have w878976 : 0 ≤ max b 0 := le_max_right _ _
  have w840202 : max b 0 < 1 := max_lt hb one_pos
  have w917417 : b ≤ max b 0 := le_max_left _ _
  obtain ⟨⟨u, v, w961853, w573381, hsq, hM⟩, -⟩ := w384631 ((3 + 2 * |c|) / (1 - max b 0))
  obtain ⟨F, w768789, iN, θ, hθ, hgen, w795580, hh⟩ := w645499 u 2 two_pos
  have w498977 : (v : F) ≠ 0 := by exact_mod_cast w961853
  have heq : (v : F) ^ 2 = aeval θ (X ^ 6 - 2 : ℤ[X]) := by
    have w911673 : θ ^ 6 = (u : F) ^ 3 := by rw [← hθ]; ring
    have w008990 := congrArg (fun q : ℚ => (q : F)) w573381
    push_cast at w008990
    rw [map_sub, map_pow, aeval_X, map_ofNat, w911673, w008990]
  have key := hc F θ v w795580 w498977 heq
  have hL := w571587 F
  have w110546 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hc' := le_abs_self c
  have hc0 := abs_nonneg c
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : 3 + 2 * |c| ≤ (1 - max b 0) * logHeight₁ u := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have hu0 : 0 ≤ logHeight₁ u := zero_le_logHeight₁ u
  have hbL : b * Real.log |(NumberField.discr F : ℝ)| ≤
      max b 0 * Real.log |(NumberField.discr F : ℝ)| := mul_le_mul_of_nonneg_right w917417 hL
  simp only [Nat.cast_one, one_mul] at key
  rcases (by omega : finrank ℚ F = 1 ∨ finrank ℚ F = 2) with hd | hd
  · have hD := w231040 F θ hgen
    rw [hd] at hD hh
    have hD' : Real.log |(NumberField.discr F : ℝ)| ≤ 1 := by
      have h' := hD
      simp only [Nat.cast_one, mul_one, sub_self, zero_mul, zero_add, one_pow] at h'
      exact h'
    have hh' : 2 * logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 :=
      mul_le_of_le_one_right w878976 hD'
    have : max b 0 * logHeight₁ u ≥ 0 := mul_nonneg w878976 hu0
    nlinarith
  · have hD := w716912 F θ u hgen hθ hsq hd
    rw [hd] at hh
    have hh' : logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 * (logHeight₁ u + 2) :=
      mul_le_mul_of_nonneg_left hD w878976
    nlinarith

theorem w596636 (fix : w496845) (w511153 : v665085) (w384631 : w279138)
    (w645499 : w400415) (w231040 : w476367) {a b B : ℝ} (hb : b < 1) (r : ℕ) (hr : 2 ≤ r) :
    ¬ w308967 (2 * r - 1) r a b B := by
  intro hF
  have he : 2 * r - 1 = (2 * r - 2) + 1 := by omega
  rw [he] at hF
  have hG := w511153.2 r (by omega)
  rw [he] at hG
  obtain ⟨c, hc⟩ := fix (2 * r - 2) r (w324735.comp (X ^ r)) (930 * r) a b B (by omega) hG hF
  have w878976 : 0 ≤ max b 0 := le_max_right _ _
  have w840202 : max b 0 < 1 := max_lt hb one_pos
  have w917417 : b ≤ max b 0 := le_max_left _ _
  obtain ⟨-, z, v, w961853, w573381, hM⟩ := w384631 (((r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1) / (1 - max b 0))
  obtain ⟨F, w768789, iN, θ, hθ, hgen, w795580, hh⟩ := w645499 z r (by omega)
  have w498977 : (v : F) ≠ 0 := by exact_mod_cast w961853
  have heq : (v : F) ^ 2 = aeval θ (w324735.comp (X ^ r)) := by
    rw [aeval_comp, map_pow, aeval_X, hθ, ← eq_ratCast (algebraMap ℚ F) z,
      aeval_algebraMap_apply, ← w573381, map_pow, eq_ratCast]
  have key := hc F θ v w795580 w498977 heq
  have hcast : (((2 * r - 2 : ℕ)) : ℝ) = 2 * (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at key
  have w110546 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : (r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1 ≤ (1 - max b 0) * logHeight₁ z := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have := w713152 w878976 w840202 w917417 (w571587 F)
    (w231040 F θ hgen) (by exact_mod_cast w110546) (by exact_mod_cast w795580) (by exact_mod_cast hr)
    (zero_le_logHeight₁ θ) key hh (zero_le_logHeight₁ z)
  linarith

theorem w041623 : w055461 := by
  intro fix w511153 w384631 w645499 w231040 w716912 b hb a B
  exact ⟨w759062 fix w511153 w384631 w645499 w231040 w716912 hb,
    fun r hr => w596636 fix w511153 w384631 w645499 w231040 hb r hr⟩

end w439130.w705092.w113691
