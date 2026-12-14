module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma w487113 (n : ℕ) : n ≤ n.totient * n.divisors.card := by
  calc n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := Finset.sum_le_sum fun d hd => by
        rw [Nat.mem_divisors] at hd
        exact Nat.le_of_dvd (Nat.totient_pos.2 (Nat.pos_of_ne_zero hd.2)) (Nat.totient_dvd_of_dvd hd.1)
    _ = n.totient * n.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma w494178 : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma w423511 (k : ℕ) {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    (((k : ℝ) + 1) ^ 2 / (8 * M ^ 3)) ^ (-1 - δ) ≤
      8 ^ (1 + δ) * M ^ (3 + 3 * δ) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [k.cast_nonneg (α := ℝ)])
  have hB : (0 : ℝ) < 8 * M ^ 3 := by positivity
  have h1 : (8 * M ^ 3) ^ (1 + δ) = 8 ^ (1 + δ) * M ^ (3 + 3 * δ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hM.le]
    congr 2
    push_cast
    ring
  have h2 : (((k : ℝ) + 1) ^ 2) ^ (-1 - δ) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    calc (((k : ℝ) + 1) ^ 2) ^ (-1 - δ) ≤ (((k : ℝ) + 1) ^ 2) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk (by linarith)
      _ = 1 / ((k : ℝ) + 1) ^ 2 := by rw [Real.rpow_neg_one, one_div]
  rw [Real.div_rpow (by positivity) hB.le, show (-1 - δ) = -(1 + δ) by ring, Real.rpow_neg hB.le,
    div_inv_eq_mul, h1, mul_comm]
  gcongr
  rwa [show (-1 - δ) = -(1 + δ) by ring] at h2

theorem w731541 : w838036 := by
  intro w293191 w254330 w717415 hDiv δ hδ
  set e : ℝ := δ / 4 with he
  have he0 : 0 < e := by positivity
  obtain ⟨C₁, hC₁⟩ := w293191 e he0
  obtain ⟨C₂, hC₂⟩ := hDiv e he0
  have w628665 : 0 < C₂ := by
    have h := hC₂ 1
    simp at h
    linarith
  set Z : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 with w512847
  have w019127 : 0 ≤ Z := tsum_nonneg fun k => by positivity
  set K : ℝ := 4 * max C₁ 0 * 8 ^ (1 + e) * Z with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C₂ * K / 2, fun M f a hM hf ha => ?_⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set p := w105180 f with hp
  rcases le_or_gt p 0 with hp0 | hp0
  · exact hp0.trans (by positivity)
  set T := ∑' k : ℕ, w570503 f (v815277 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3))) with hT
  have w438916 : T ≤ ENNReal.ofReal (max C₁ 0 * 8 ^ (1 + e) * (M : ℝ) ^ (3 + 3 * e) * Z) := by
    rw [w512847, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun k => by positivity) (w494178.mul_left _)]
    refine ENNReal.tsum_le_tsum fun k => ?_
    refine (hC₁ M f a hM hf ha _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C₁ * (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)) ^ (-1 - e)
        ≤ max C₁ 0 * (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)) ^ (-1 - e) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₁ 0 * (8 ^ (1 + e) * (M : ℝ) ^ (3 + 3 * e) * (1 / ((k : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (w423511 k hMr he0) (le_max_right _ _)
      _ = _ := by ring
  have w137697 : (M.totient : ℝ) * (2 * M) * p ≤ K * (M : ℝ) ^ (3 + 3 * e) := by
    have h1 := (w254330 M f hM).2
    have h2 := w717415 M f hM
    have h3 : ((M.totient * (2 * M) : ℕ) : ℝ≥0∞) * ENNReal.ofReal p ≤
        4 * ENNReal.ofReal (max C₁ 0 * 8 ^ (1 + e) * (M : ℝ) ^ (3 + 3 * e) * Z) := by
      calc ((M.totient * (2 * M) : ℕ) : ℝ≥0∞) * ENNReal.ofReal p
          ≤ ((M.totient * (2 * M) : ℕ) : ℝ≥0∞) * (2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})) :=
            by gcongr
        _ = 2 * ((M.totient * (2 * M) : ℝ≥0∞) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})) := by
            push_cast; ring
        _ ≤ 2 * (2 * T) := by gcongr
        _ ≤ 2 * (2 * ENNReal.ofReal (max C₁ 0 * 8 ^ (1 + e) * (M : ℝ) ^ (3 + 3 * e) * Z)) := by
            gcongr
        _ = _ := by ring
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    calc (M.totient : ℝ) * (2 * M) * p = ((M.totient * (2 * M) : ℕ) : ℝ) * p := by push_cast; ring
      _ ≤ 4 * (max C₁ 0 * 8 ^ (1 + e) * (M : ℝ) ^ (3 + 3 * e) * Z) := h3
      _ = K * (M : ℝ) ^ (3 + 3 * e) := by rw [hK]; ring
  have hφ : (M : ℝ) ≤ M.totient * (C₂ * (M : ℝ) ^ e) := by
    have h := w487113 M
    calc (M : ℝ) ≤ (M.totient : ℝ) * M.divisors.card := by exact_mod_cast h
      _ ≤ M.totient * (C₂ * (M : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left (hC₂ M) (Nat.cast_nonneg _)
  have w462571 : (M : ℝ) ^ (3 + 3 * e) * (M : ℝ) ^ e = (M : ℝ) ^ 2 * (M : ℝ) ^ (1 + δ) := by
    rw [← Real.rpow_add hMr, ← Real.rpow_natCast, ← Real.rpow_add hMr, he]
    congr 1
    push_cast
    ring
  have key : 2 * (M : ℝ) ^ 2 * p ≤ 2 * (M : ℝ) ^ 2 * (C₂ * K / 2 * (M : ℝ) ^ (1 + δ)) := by
    calc 2 * (M : ℝ) ^ 2 * p = 2 * M * p * M := by ring
      _ ≤ 2 * M * p * (M.totient * (C₂ * (M : ℝ) ^ e)) :=
          mul_le_mul_of_nonneg_left hφ (by positivity)
      _ = C₂ * (M : ℝ) ^ e * ((M.totient : ℝ) * (2 * M) * p) := by ring
      _ ≤ C₂ * (M : ℝ) ^ e * (K * (M : ℝ) ^ (3 + 3 * e)) :=
          mul_le_mul_of_nonneg_left w137697 (by positivity)
      _ = C₂ * K * ((M : ℝ) ^ (3 + 3 * e) * (M : ℝ) ^ e) := by ring
      _ = 2 * (M : ℝ) ^ 2 * (C₂ * K / 2 * (M : ℝ) ^ (1 + δ)) := by rw [w462571]; ring
  exact le_of_mul_le_mul_left key (by positivity)

end w387988
