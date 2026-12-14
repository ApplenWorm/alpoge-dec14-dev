import P.M36082
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section

open Height Polynomial Filter Asymptotics

namespace w439130.w733592.w446083

theorem w847401 (p : Polynomial ℚ) :
    ∃ (P : ℕ → ℤ) (c : ℤ), c ≠ 0 ∧ ∀ n : ℕ, (P n : ℚ) = c * p.eval (n : ℚ) := by
  obtain ⟨c, hc, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨fun n => (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p).eval (n : ℤ), c,
    nonZeroDivisors.ne_zero hc, fun n => ?_⟩
  have := congrArg (Polynomial.eval ((n : ℤ) : ℚ)) hP
  simpa [zsmul_eq_mul] using this

theorem w966435 (f g : Polynomial ℚ) (hfg : IsCoprime f g) :
    ∃ (a b : ℕ → ℤ) (B R : ℤ), B ≠ 0 ∧ R ≠ 0 ∧ ∀ n : ℕ,
      (a n : ℚ) = B * f.eval (n : ℚ) ∧ (b n : ℚ) = B * g.eval (n : ℚ) ∧
        ∀ k : ℤ, k ∣ a n → k ∣ b n → k ∣ R := by
  obtain ⟨u, v, huv⟩ := hfg
  obtain ⟨w727035, cf, hcf, hPf⟩ := w847401 f
  obtain ⟨w743646, cg, hcg, w676923⟩ := w847401 g
  obtain ⟨w205455, w144888, hcu, w577635⟩ := w847401 u
  obtain ⟨w996845, w321856, w144612, w403388⟩ := w847401 v
  refine ⟨fun n => cg * w727035 n, fun n => cf * w743646 n, cf * cg, cf * cg * w144888 * w321856,
    mul_ne_zero hcf hcg, mul_ne_zero (mul_ne_zero (mul_ne_zero hcf hcg) hcu) w144612,
    fun n => ⟨?_, ?_, ?_⟩⟩
  · push_cast
    rw [hPf n]
    ring
  · push_cast
    rw [w676923 n]
    ring
  · intro k hka w777486
    have key : w321856 * w205455 n * (cg * w727035 n) + w144888 * w996845 n * (cf * w743646 n) = cf * cg * w144888 * w321856 := by
      have h1 := congrArg (Polynomial.eval (n : ℚ)) huv
      simp only [eval_add, eval_mul, eval_one] at h1
      have : ((w321856 * w205455 n * (cg * w727035 n) + w144888 * w996845 n * (cf * w743646 n) : ℤ) : ℚ) =
          ((cf * cg * w144888 * w321856 : ℤ) : ℚ) := by
        push_cast
        rw [w577635 n, w403388 n, hPf n, w676923 n]
        linear_combination ((cf : ℚ) * cg * w144888 * w321856) * h1
      exact_mod_cast this
    rw [← key]
    exact dvd_add (dvd_mul_of_dvd_right hka _) (dvd_mul_of_dvd_right w777486 _)

theorem w835536 (a b R : ℤ) (hb : b ≠ 0) (hR : R ≠ 0)
    (hdvd : ∀ k : ℤ, k ∣ a → k ∣ b → k ∣ R) :
    max |(a : ℝ)| |(b : ℝ)| ≤ |(R : ℝ)| * mulHeight₁ ((a : ℚ) / b) := by
  set q : ℚ := (a : ℚ) / b with hq
  have hqb : (q.num : ℚ) * b = a * q.den := by
    have h1 : q * b = a := by
      rw [hq]
      field_simp
    rw [← Rat.mul_den_eq_num q]
    linear_combination (q.den : ℚ) * h1
  have w193008 : q.num * b = a * q.den := by exact_mod_cast hqb
  have hden : (q.den : ℤ) ∣ b := by
    refine Int.dvd_of_dvd_mul_right_of_gcd_one (b := q.num) ⟨a, by rw [w193008]; ring⟩ ?_
    rw [Int.gcd_comm]
    exact q.reduced
  obtain ⟨k, hk⟩ := hden
  have hak : a = q.num * k := by
    have w579870 : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
    apply mul_left_cancel₀ w579870
    linear_combination (-1 : ℤ) * w193008 + q.num * hk
  have w942730 : k ∣ R := hdvd k ⟨q.num, by rw [hak]; ring⟩ ⟨q.den, by rw [hk]; ring⟩
  have w027632 : |k| ≤ |R| := Int.le_of_dvd (abs_pos.mpr hR) ((abs_dvd_abs _ _).mpr w942730)
  have hk' : |(k : ℝ)| ≤ |(R : ℝ)| := by exact_mod_cast w027632
  have ha' : |(a : ℝ)| = |(q.num : ℝ)| * |(k : ℝ)| := by
    rw [hak]
    push_cast
    exact abs_mul _ _
  have hb' : |(b : ℝ)| = (q.den : ℝ) * |(k : ℝ)| := by
    rw [hk]
    push_cast
    rw [abs_mul, Nat.abs_cast]
  rw [Rat.mulHeight₁_eq_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  apply max_le
  · rw [ha', mul_comm]
    exact mul_le_mul hk' (le_max_left _ _) (abs_nonneg _) (abs_nonneg _)
  · rw [hb', mul_comm]
    exact mul_le_mul hk' (le_max_right _ _) (Nat.cast_nonneg _) (abs_nonneg _)

theorem w380318 (h : Polynomial ℚ) (hh : h ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ h.natDegree ≤ K * |((h.eval (n : ℚ) : ℚ) : ℝ)| := by
  set H := h.map (algebraMap ℚ ℝ) with hH
  have w308160 : (h.leadingCoeff : ℝ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hh
  obtain ⟨c, hc, hw⟩ := (Polynomial.isEquivalent_atTop_lead (P := H)).symm.isBigO.exists_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hw.bound)
  refine ⟨c / |(h.leadingCoeff : ℝ)|, div_pos hc (abs_pos.mpr w308160), N, fun n hn => ?_⟩
  have hbound := hN n hn
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, hH,
    Polynomial.eval_natCast_map] at hbound
  rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr w308160), mul_comm]
  simpa using hbound

theorem w124339 (f g : Polynomial ℚ) (hfg : IsCoprime f g) :
    ∃ (C' : ℝ) (N₀ : ℕ), ∀ n : ℕ, N₀ ≤ n → g.eval (n : ℚ) ≠ 0 →
      ((max f.natDegree g.natDegree : ℕ) : ℝ) * Real.log n ≤
        logHeight₁ (f.eval (n : ℚ) / g.eval (n : ℚ)) + C' := by
  obtain ⟨a, b, B, R, hB, hR, hab⟩ := w966435 f g hfg
  set d := max f.natDegree g.natDegree with hd
  have w829616 : ∃ h : Polynomial ℚ, h.natDegree = d ∧ ∀ n : ℕ,
      |(B : ℝ)| * |((h.eval (n : ℚ) : ℚ) : ℝ)| ≤ max |(a n : ℝ)| |(b n : ℝ)| := by
    rcases le_total g.natDegree f.natDegree with hle | hle
    · refine ⟨f, (max_eq_left hle).symm, fun n => le_trans (le_of_eq ?_) (le_max_left _ _)⟩
      rw [← abs_mul]
      congr 1
      exact_mod_cast (hab n).1.symm
    · refine ⟨g, (max_eq_right hle).symm, fun n => le_trans (le_of_eq ?_) (le_max_right _ _)⟩
      rw [← abs_mul]
      congr 1
      exact_mod_cast (hab n).2.1.symm
  obtain ⟨h, w061861, w003360⟩ := w829616
  rcases Nat.eq_zero_or_pos d with w579870 | w372449
  · refine ⟨0, 0, fun n _ _ => ?_⟩
    rw [w579870]
    simpa using zero_le_logHeight₁ _
  have w767044 : h ≠ 0 := by
    rintro rfl
    simp at w061861
    omega
  obtain ⟨K, hK, N, hN⟩ := w380318 h w767044
  refine ⟨Real.log (K * |(R : ℝ)| / |(B : ℝ)|), max N 1, fun n hn hg => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have w407423 : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have w872332 : b n ≠ 0 := by
    intro h0
    have w055743 := (hab n).2.1
    rw [h0, Int.cast_zero] at w055743
    exact hg ((mul_eq_zero.1 w055743.symm).resolve_left w407423)
  have hq : f.eval (n : ℚ) / g.eval (n : ℚ) = (a n : ℚ) / (b n : ℚ) := by
    rw [(hab n).1, (hab n).2.1, mul_div_mul_left _ _ w407423]
  have hA := w835536 (a n) (b n) R w872332 hR (hab n).2.2
  rw [hq, logHeight₁_eq_log_mulHeight₁]
  have hB' : 0 < |(B : ℝ)| := abs_pos.mpr (by exact_mod_cast hB)
  have hR' : 0 < |(R : ℝ)| := abs_pos.mpr (by exact_mod_cast hR)
  have hH : 0 < mulHeight₁ ((a n : ℚ) / b n) := mulHeight₁_pos _
  have w462571 : (n : ℝ) ^ d ≤ K * |(R : ℝ)| / |(B : ℝ)| * mulHeight₁ ((a n : ℚ) / b n) := by
    have h1 := hN n hnN
    rw [w061861] at h1
    calc (n : ℝ) ^ d ≤ K * |((h.eval (n : ℚ) : ℚ) : ℝ)| := h1
      _ ≤ K * (|(R : ℝ)| * mulHeight₁ ((a n : ℚ) / b n) / |(B : ℝ)|) := by
        gcongr
        rw [le_div_iff₀ hB', mul_comm]
        exact (w003360 n).trans hA
      _ = K * |(R : ℝ)| / |(B : ℝ)| * mulHeight₁ ((a n : ℚ) / b n) := by ring
  have hnpos : (0 : ℝ) < (n : ℝ) ^ d := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  calc (d : ℝ) * Real.log n = Real.log ((n : ℝ) ^ d) := (Real.log_pow (n : ℝ) d).symm
    _ ≤ Real.log (K * |(R : ℝ)| / |(B : ℝ)| * mulHeight₁ ((a n : ℚ) / b n)) :=
      Real.log_le_log hnpos w462571
    _ = Real.log (mulHeight₁ ((a n : ℚ) / b n)) + Real.log (K * |(R : ℝ)| / |(B : ℝ)|) := by
      rw [Real.log_mul (by positivity) hH.ne', add_comm]

end w439130.w733592.w446083
