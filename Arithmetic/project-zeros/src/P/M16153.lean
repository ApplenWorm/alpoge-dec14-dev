module
public import P.M48164

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w950352
open w883580

theorem w745615 {T G Λ δ S N c : ℝ} (hT : (1000000 : ℝ) ≤ T) (hc : 0 < c) (w251034 : c ≤ T) (hG : 1 ≤ G)
    (hδ : 0 < δ) (w903400 : 1 / δ ≤ T) (w595136 : 0 ≤ N) (hN : N ≤ 2 * (G ^ 2 * T ^ 2)) (hS1 : G ≤ S)
    (hS2 : S ≤ 21 * (G ^ 3 * T ^ 2)) (hΛ : G ^ 20 * T ^ 400 ≤ Λ) :
    N * (N * (G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * Λ)) ≤ c⁻¹ / 2 := by
  have w857782 : 1 ≤ T := le_trans (by norm_num) hT
  have w871604 : 0 < S := by linarith
  have w951818 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hA : G + 2000 * S * (2 * S / δ) ≤ 4001 * S ^ 2 * T := by
    have w694113 : G ≤ S ^ 2 * T := by
      have h1 : S ≤ S ^ 2 := by nlinarith
      have h2 : S ^ 2 ≤ S ^ 2 * T := le_mul_of_one_le_right (by positivity) w857782
      linarith
    calc G + 2000 * S * (2 * S / δ) = G + 2000 * S * (2 * S * (1 / δ)) := by ring
      _ ≤ G + 2000 * S * (2 * S * T) := by gcongr
      _ = G + 4000 * (S ^ 2 * T) := by ring
      _ ≤ S ^ 2 * T + 4000 * (S ^ 2 * T) := by linarith
      _ = 4001 * S ^ 2 * T := by ring
  have hB : 1 / δ ^ 2 ≤ T ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) w903400 2
  have heq : N * (N * (G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * Λ)) =
      (N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2)) / Λ := by
    field_simp
  have h0 : 0 ≤ G + 2000 * S * (2 * S / δ) := by positivity
  have hnum : N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2) ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) := by
    calc N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2)
        ≤ N * N * (4001 * S ^ 2 * T) * (8 * S) * T ^ 2 := by gcongr
      _ = 32008 * (N ^ 2 * (S ^ 3 * T ^ 3)) := by ring
      _ ≤ 32008 * ((2 * (G ^ 2 * T ^ 2)) ^ 2 * ((21 * (G ^ 3 * T ^ 2)) ^ 3 * T ^ 3)) := by gcongr
      _ = 1185704352 * (G ^ 13 * T ^ 13) := by ring
      _ ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) := by gcongr; norm_num
  have hfin : 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * c) ≤ G ^ 20 * T ^ 400 := by
    have g1 : G ^ 13 ≤ G ^ 20 := pow_le_pow_right₀ hG (by norm_num)
    have t2 : 4 * 10 ^ 9 * T ^ 14 ≤ T ^ 400 := by
      have a1 : T ^ 16 ≤ T ^ 400 := pow_le_pow_right₀ w857782 (by norm_num)
      have a2 : (4 * 10 ^ 9 : ℝ) ≤ T ^ 2 := by nlinarith
      have a3 : 4 * 10 ^ 9 * T ^ 14 ≤ T ^ 2 * T ^ 14 := mul_le_mul_of_nonneg_right a2 (by positivity)
      have w560602 : T ^ 2 * T ^ 14 = T ^ 16 := by ring
      linarith
    calc 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * c) ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * T) := by gcongr
      _ = G ^ 13 * (4 * 10 ^ 9 * T ^ 14) := by ring
      _ ≤ G ^ 20 * T ^ 400 := by gcongr
  rw [heq]
  calc N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2) / Λ
      ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) / Λ := div_le_div_of_nonneg_right hnum w951818.le
    _ ≤ c⁻¹ / 2 := by
      have e : c⁻¹ / 2 * Λ = Λ / (2 * c) := by field_simp
      rw [div_le_iff₀ w951818, e, le_div_iff₀ (by positivity)]
      linarith

theorem w152778 {T G N c : ℝ} (hc : 100 ≤ c) (hT : c ^ 3 = T) (hG : 0 < G) (hN : G ^ 2 * T ^ 2 ≤ N) :
    19 * (c⁻¹ / 100) + 2 * G / Real.sqrt N + 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ c⁻¹ := by
  subst hT
  have hc0 : 0 < c := by linarith
  have w009678 : 10000 ≤ c ^ 2 := by nlinarith
  have w232560 : 0 < G * c ^ 3 := by positivity
  have t1 : 2 * G / Real.sqrt N ≤ c⁻¹ / 100 := by
    have hsq : G * c ^ 3 ≤ Real.sqrt N := by
      have h := Real.sqrt_le_sqrt (show (G * c ^ 3) ^ 2 ≤ N by nlinarith)
      rwa [Real.sqrt_sq w232560.le] at h
    calc 2 * G / Real.sqrt N ≤ 2 * G / (G * c ^ 3) := div_le_div_of_nonneg_left (by positivity) w232560 hsq
      _ = 2 / c ^ 3 := by field_simp
      _ ≤ c⁻¹ / 100 := by
        rw [div_le_iff₀ (by positivity)]
        have e : c⁻¹ / 100 * c ^ 3 = c ^ 2 / 100 := by field_simp
        rw [e]; linarith
  have t2 : 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ c⁻¹ / 2 := by
    have hq : 0 < G * c ^ 3 / c := by positivity
    have hsq : G * c ^ 3 / c ≤ Real.sqrt (N * (c⁻¹ / 2)) := by
      have h1 : (G * c ^ 3 / c) ^ 2 ≤ N * (c⁻¹ / 2) := by
        have e1 : (G * c ^ 3 / c) ^ 2 = G ^ 2 * (c ^ 3) ^ 2 * (1 / c ^ 2) := by field_simp
        have e2 : 1 / c ^ 2 ≤ c⁻¹ / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
          have : c⁻¹ * c ^ 2 = c := by field_simp
          rw [this]; linarith
        rw [e1]
        calc G ^ 2 * (c ^ 3) ^ 2 * (1 / c ^ 2) ≤ N * (1 / c ^ 2) := by gcongr
          _ ≤ N * (c⁻¹ / 2) := mul_le_mul_of_nonneg_left e2 (le_trans (by positivity) hN)
      have h := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hq.le] at h
    calc 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ 2 * G / (G * c ^ 3 / c) := div_le_div_of_nonneg_left (by positivity) hq hsq
      _ = 2 / c ^ 2 := by field_simp
      _ ≤ c⁻¹ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have e : c⁻¹ / 2 * c ^ 2 = c / 2 := by field_simp
        rw [e]; linarith
  have w694113 : 19 * (c⁻¹ / 100) + c⁻¹ / 100 + c⁻¹ / 2 ≤ c⁻¹ := by
    have : 0 < c⁻¹ := inv_pos.2 hc0
    linarith
  linarith

theorem w095949 {sc : w816080} (hT : w648824.w841544 sc) :
    let ε := w648824.v670591 sc 1
    let δ := ε / 100
    let N := ⌈sc.G ^ 2 * sc.T ^ 2⌉₊
    let S := N * (sc.G + 8 * δ) + sc.G + 2 * δ
    0 < δ ∧ 0 < N ∧ ε / 2 + N * (N * (sc.G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * sc.ω.Λ)) ≤ ε ∧
      19 * δ + 2 * sc.G / Real.sqrt N + 2 * sc.G / Real.sqrt (N * (ε / 2)) ≤ ε := by
  intro ε δ N S
  have w998105 : ε = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  have w285423 : δ = ε / 100 := rfl
  have w070265 : N = ⌈sc.G ^ 2 * sc.T ^ 2⌉₊ := rfl
  have hSd : S = N * (sc.G + 8 * δ) + sc.G + 2 * δ := rfl
  clear_value ε δ N S
  obtain ⟨w404670, -, he⟩ := hT
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.w659948
  have w022898 : 0 < sc.e := sc.w126749
  generalize sc.T = T at *
  generalize sc.G = G at *
  generalize sc.ω.Λ = Λ at *
  generalize sc.e = e at *
  have w857782 : (1000000 : ℝ) ≤ T := by
    calc (1000000 : ℝ) = 10 ^ 6 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := w404670
  clear w404670
  have w735590 : 0 < T := by linarith
  have w417284 : 1 ≤ G := by linarith
  have w914767 : 0 < G := by linarith
  obtain ⟨c, hcpos, hc3, hε⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 3 = T ∧ ε = c⁻¹ := by
    refine ⟨T ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos w735590 _, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul w735590.le]; norm_num
    · rw [w998105, pow_one, Real.rpow_neg w735590.le]
  clear w998105
  have w877290 : 100 ≤ c := by
    by_contra h
    push Not at h
    have : c ^ 3 < 100 ^ 3 := pow_lt_pow_left₀ h hcpos.le (by norm_num)
    linarith
  have w009678 : 10000 ≤ c ^ 2 := by nlinarith
  have w251034 : c ≤ T := by rw [← hc3]; nlinarith
  have w251178 : e * T ^ 20 ≤ 1 := by
    have w739633 : T ^ (-20 : ℝ) = (T ^ 20)⁻¹ := by
      rw [Real.rpow_neg w735590.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [w739633] at he
    have hp : 0 < T ^ 20 := by positivity
    calc e * T ^ 20 ≤ (T ^ 20)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right he hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have w528228 : G ^ 20 * T ^ 400 ≤ Λ := by
    have h1 : G * T ^ 20 ≤ G / e := by
      rw [le_div_iff₀ w022898]
      nlinarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 20
    rw [mul_pow, ← pow_mul] at h2
    exact h2.trans hΛ
  have hδ : δ = 1 / (100 * c) := by rw [w285423, hε]; field_simp
  have w082940 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have w903400 : 1 / δ ≤ T := by rw [hδ, one_div_one_div, ← hc3]; nlinarith
  have w634438 : 1 ≤ G ^ 2 * T ^ 2 := by
    have : 1 ≤ G ^ 2 := one_le_pow₀ w417284
    have : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hN1 : G ^ 2 * T ^ 2 ≤ N := by rw [w070265]; exact Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * (G ^ 2 * T ^ 2) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ G ^ 2 * T ^ 2 by positivity)
    rw [← w070265] at this
    linarith
  have w128625 : 0 < N := by
    rw [w070265]; exact Nat.ceil_pos.2 (by positivity)
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hS1 : G ≤ S := by rw [hSd]; nlinarith
  have hS2 : S ≤ 21 * (G ^ 3 * T ^ 2) := by
    have a : G + 8 * δ ≤ 9 * G := by linarith
    have b : (N : ℝ) * (G + 8 * δ) ≤ 2 * (G ^ 2 * T ^ 2) * (9 * G) :=
      mul_le_mul hN2 a (by linarith) (by positivity)
    have c' : G ≤ G ^ 3 * T ^ 2 := by
      have : G * 1 ≤ G * (G ^ 2 * T ^ 2) := mul_le_mul_of_nonneg_left w634438 w914767.le
      nlinarith
    rw [hSd]; nlinarith
  refine ⟨w082940, w128625, ?_, ?_⟩
  · have := w745615 w857782 hcpos w251034 w417284 w082940 w903400 w595136 hN2 hS1 hS2 w528228
    rw [hε]; linarith
  · have := w152778 w877290 hc3 w914767 hN1
    rw [w285423, hε]; exact this

end w920300.w950352
