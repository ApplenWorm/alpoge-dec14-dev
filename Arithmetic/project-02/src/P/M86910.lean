import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w608852

lemma w573633 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma w698957 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := w573633 w m
  have hn := w573633 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma w187608 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (v220501 t).map f = v220501 (f t) := by
  simp [v220501, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma v638606 (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma w707343 {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (w573381 : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have w710418 : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have w095233 : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have w669565 : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra w713276
  have w714513 : O.valuation (t : L) < 1 := lt_of_le_of_ne w669565 w713276
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) w714513
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) w573381
  rw [w095233, h2] at h3
  exact lt_irrefl _ h3

lemma w039015 {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma v578396 {a ap K C0 B L w603763 : ℝ} (hap : ap = max a 0) (w536522 : 0 ≤ w603763)
    (hps : w603763 ≤ K + 3 * L) (w619423 : C0 + ap * K + B < 3 * (1 - ap) * L)
    (w800715 : 3 * L - C0 ≤ a * w603763 + B) : False := by
  have w185276 : 0 ≤ ap := hap ▸ le_max_right _ _
  have w694113 : a * w603763 ≤ ap * (K + 3 * L) :=
    calc a * w603763 ≤ ap * w603763 := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) w536522
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps w185276
  nlinarith

end w608852

theorem w397235 : w733607 := by
  intro w895930 w252779 w736285 w204204 w630093 w190408 a ha b B hF
  obtain ⟨R, w221876, w726387⟩ := w204204
  obtain ⟨c, t₀, hc0, w749115⟩ := w630093
  set ap := max a 0 with hap
  have w781299 : ap < 1 := max_lt ha one_pos
  have w185276 : 0 ≤ ap := le_max_right _ _
  set K : ℝ := Real.log (small 2) + Real.log 6 with hK
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 with w819175
  have w698251 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ j := ⟨_, rfl⟩
  have w268762 : j < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have w098222 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have w846707 : t₀ ≤ t := by omega
  have w270896 : Real.log t = j * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have w619423 : C0 + ap * K + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [w270896]
    have : (j₁ : ℝ) ≤ j := by rw [hj]; push_cast; linarith
    nlinarith
  have w245098 : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow j (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨⟨b', w878976, hb'⟩, habs, w062291, w244452⟩ := w190408 t a' w098222 rfl
  have w797223 : (13 : ℤ) ≤ t := by exact_mod_cast w098222
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have w646646 : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  set N : ℤ := 6 * ((t : ℤ) * M) with hN
  set n : ℤ := (small 2 : ℤ) * M with hn
  have hs0 : 0 < small 2 := Nat.factorial_pos _
  have w595136 : N ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by omega) w646646.ne')
  have w143865 : n ≠ 0 := mul_ne_zero (by exact_mod_cast hs0.ne') w646646.ne'
  have w456114 : w085875 (1 + 1) (v220501 (t : ℤ)) N := by
    intro κ _ w368485
    rw [w608852.w187608]
    simp only [hN, hM, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_one,
      Int.cast_natCast] at w368485
    obtain ⟨w911673, hp⟩ := mul_ne_zero_iff.1 w368485
    simp only [eq_intCast, Int.cast_natCast]
    exact (w736285 κ (t : κ) w911673).1 (by rw [show (t : κ) * (t + 1) * (3 * t - 1) * (t - 3) =
      (t : κ) * ((t + 1) * (3 * t -          1) * (t - 3)) by ring]; exact hp)
  obtain ⟨S, hS, hS0, w886785⟩ := w895930 ℚ n w143865
  have hp : ∀ v : InfinitePlace ℚ, (C ((t : ℚ) / c) * (X - 1)).natDegree ≤ 1 ∧
      (C ((t : ℚ) / c) * (X - 1)).eval a' ≠ 0 ∧ ∀ σ : ℚ →+* ℂ, InfinitePlace.mk σ = v →
        4 * v296260 ((C ((t : ℚ) / c) * (X - 1)).map σ) ((v220501 (t : ℤ)).map (Int.castRingHom ℂ))
          ≤ 1 := by
    intro v
    refine ⟨by compute_degree!, ?_, fun σ _ => ?_⟩
    · simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one]
      refine mul_ne_zero (div_ne_zero (by positivity) (by exact_mod_cast hc0)) fun h => ?_
      rw [h, abs_zero] at w062291
      norm_num at w062291
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, w608852.w187608]
      simp only [map_div₀, map_natCast]
      exact w749115 t w846707
  have w463900 : ∀ (L : Type) [Field L] [Algebra ℚ L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), y ≠ 0 → y ^ 2 = aeval x (v220501 (t : ℤ)) →
        w611105 O D x y (R * x ^ 1 / y * D x) ∧
          (O.valuation (algebraMap ℚ L a') < 1 → w611105 O D x y (R / y * D x)) := by
    intro L _ _ D O x y hy hxy
    have h := w726387 (t : ℤ) L D O x y w245098 hy hxy
    exact ⟨by simpa only [pow_one] using h.1, fun w573381 => h.2 (w608852.w707343 O t w098222 a' rfl w573381)⟩
  obtain ⟨A, hA, w926297, w800715⟩ := w252779 ℚ 1 R (v220501 (t : ℤ)) N a' b'
    (fun _ => C ((t : ℚ) / c) * (X - 1)) w595136 w221876 w456114 w878976 hb' hp w463900
  have hS' : ∀ w ∉ S, w060234 2 A w.1 := by
    intro w hw
    obtain ⟨w387345, w777156⟩ := w608852.w698957 w (small 2) M (hS w hw)
    have w480449 := w387345
    have w157548 : 78 ∣ small 2 := by
      unfold small; exact Nat.dvd_factorial (by norm_num) (by norm_num)
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small 2 : ℤ) := by exact_mod_cast w157548
    rw [hq] at w387345
    have w804777 := (w608852.w698957 w 78 q w387345).1
    have w713144 := w608852.w698957 w 6 13 (by norm_num at w804777 ⊢; exact w804777)
    have w038255 : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := w713144.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have hN1 : w ((N : ℤ) : ℚ) = 1 := by
      show w (((6 * ((t : ℤ) * M)) : ℤ) : ℚ) = 1
      rw [Int.cast_mul, Int.cast_mul, map_mul, map_mul, w713144.1, w038255, w777156]; norm_num
    rw [Int.cast_natCast] at w480449
    exact w926297 w hN1 w480449
  have w092569 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) A S hA hS' 1 one_pos
  have hb := w800715 _ w092569
  simp only [Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr, Int.cast_one,
    abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique, w608852.v638606,
    Rat.infinitePlace_apply, eval_mul, eval_C, eval_sub, eval_X, eval_one] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have w733085 : (13 : ℝ) ≤ t := by exact_mod_cast w098222
  have w462619 : (0 : ℝ) < t := by linarith only [w733085]
  have w618899 : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c) ≤
      Real.log ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
    have w376869 : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 w062291
    have hx : (t : ℝ) / (8 * c) ≤ ((|(t : ℚ) / c * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|(t : ℚ) / c * (a' - 1)| : ℚ) = t / c * |a' - 1| by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < t / c)]]
      push_cast at w376869 ⊢
      calc (t : ℝ) / (8 * c) = t / c * (1 / 8) := by field_simp
        _ ≤ t / c * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div w462619.ne' (by positivity), Real.log_mul (by norm_num) hc.ne'] at this
  have w048101 : (0 : ℝ) < small 2 := by exact_mod_cast hs0
  have hnR : ((n : ℤ) : ℝ) = (small 2 : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3)) := by
    show ((((small 2 : ℕ) : ℤ) * (((t : ℤ) + 1) * (3 * t - 1) * (t - 3)) : ℤ) : ℝ) = _
    push_cast; ring
  obtain ⟨w523992, w519254⟩ := w608852.w039015 w733085
  have hps : w563039 (S : Set (FinitePlace ℚ)) ≤ K + 3 * Real.log t := by
    have h := w886785
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnR, abs_of_pos (mul_pos w048101 w523992),
      Real.log_mul w048101.ne' w523992.ne'] at h
    rw [hK]; linarith only [h, w519254]
  rw [w618899, sub_zero] at hb
  exact w608852.v578396 hap hS0 hps w619423
    (by linarith only [hb, w244452, hlg, w819175])

end w439130.w705092.w113691
