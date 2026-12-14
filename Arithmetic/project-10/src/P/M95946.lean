module
public import P.M20256

public section

namespace w387988

open PowerSeries

section Map

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

private lemma w323448 (φ : A⟦X⟧) :
    constantCoeff (map f φ) = f (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma w647719 (φ : A⟦X⟧) :
    derivative (map f φ) = map f (derivative φ) := by
  ext n
  simp [coeff_derivative, coeff_map]

private lemma w363669 (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧}
    (h : w455211 W P) : w455211 (W.map f) (map f P.1, map f P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [w323448, h1], by simp [w323448, h2], ?_⟩
  have := congrArg (map f) h3
  simpa [map_C] using this

private lemma w889530 (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    map f (w735418 W P) = w735418 (W.map f) (map f P.1, map f P.2) := by
  have h2 : map f (2 : A⟦X⟧) = 2 := map_ofNat _ 2
  have h3 : map f (3 : A⟦X⟧) = 3 := map_ofNat _ 3
  simp [w735418, map_C, h2, h3]

private lemma w742809 (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧}
    (h : w224765 W P φ) : w224765 (W.map f) (map f P.1, map f P.2) (map f φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [w323448, h1, map_zero], ?_⟩
  have := congrArg (map f) h2
  rw [map_mul, ← w647719, ← w647719, w889530] at this
  exact this

end Map

private lemma w589720 (ψ : ℤ⟦X⟧) :
    map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) ψ) = map (Int.castRingHom ℂ) ψ := by
  ext n
  simp [coeff_map]

private lemma w650641 {a : ℕ → ℤ} (ha : w041862 a) (n : ℕ) :
    ‖(a n : ℂ) / n‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
  have hcard : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have w977415 : √(n : ℝ) ≤ n := (Real.sqrt_le_left hn'.le).2 (by nlinarith)
  calc ‖(a n : ℂ)‖ = |(a n : ℝ)| := Complex.norm_intCast (a n)
    _ ≤ n.divisors.card * √(n : ℝ) := ha n
    _ ≤ n * n := mul_le_mul hcard w977415 (Real.sqrt_nonneg _) hn'.le

private lemma w835690 {a : ℕ → ℤ} (ha : w041862 a) :
    ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) (w944940 a q) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  have hq' : ‖(‖q‖ : ℝ)‖ < 1 := by simpa using hq
  have hs : Summable (fun n : ℕ ↦ (a n : ℂ) / n * q ^ n) :=
    Summable.of_norm_bounded (g := fun n : ℕ ↦ (n : ℝ) ^ 1 * ‖q‖ ^ n)
      (summable_pow_mul_geometric_of_norm_lt_one 1 hq') fun n ↦ by
        rw [norm_mul, norm_pow, pow_one]
        exact mul_le_mul_of_nonneg_right (w650641 ha n) (by positivity)
  have hc : (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) = fun n ↦ (a n : ℂ) / n * q ^ n := by
    ext n
    simp [coeff_map]
  rw [hc, w944940]
  exact hs.hasSum

theorem w961666 : w962310 := by
  intro w342697 w998263 w199491 w075152 w063938 w690977 W L a w414027 hL ha
  have w018247 : constantCoeff (PowerSeries.mk fun n ↦ (a n : ℚ) / n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  obtain ⟨P, hP, w387655⟩ := w342697 W _ w018247 (w998263 W a ha)
  have hPc := w363669 (Int.castRingHom ℂ) W hP
  have w607569 := w742809 (Rat.castHom ℂ) _ w387655
  rw [WeierstrassCurve.map_map, w589720, w589720,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
      RingHom.ext_int _ _] at w607569
  obtain ⟨Q, hQ, w757490, w723079⟩ :=
    w199491 _ L hL _ (w944940 a) w607569.1 (w835690 (w690977 W a ha))
  have w631905 := ((w075152 ℂ _).2 Q _ _ _ hQ hPc w757490 w607569)
  have w146387 : Q.1 = map (Int.castRingHom ℂ) P.1 := by
    ext n
    exact ((w631905 (n + 1)).1.mpr fun _ _ ↦ rfl) n (Nat.lt_succ_self n)
  have hQ' : w455211 (W.map (Int.castRingHom ℂ)) (map (Int.castRingHom ℂ) P.1, Q.2) := by
    rw [← w146387]
    exact hQ
  have w376242 : Q.2 = map (Int.castRingHom ℂ) P.2 :=
    (w063938 ℂ _ _ hPc.1).unique hQ' hPc
  refine ⟨fun n ↦ coeff n P.2, ?_⟩
  filter_upwards [w723079] with q hq
  rw [w376242] at hq
  simpa [coeff_map] using hq

end w387988
