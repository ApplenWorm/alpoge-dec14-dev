module

public import P.M87307
public import P.M25410

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

theorem w032242 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1)
    {w : ℂ} (hw : 1 < w.re) :
    ∫ t in Set.Ioi (0 : ℝ), (w006301 a (exp t) : ℂ) * Complex.exp (-w * t) =
      (w ^ 2)⁻¹ * ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) := by
  have hw0 : 0 < w.re := by linarith
  set F : ℕ → ℝ → ℂ := fun n t => if n.Prime then
    ((a n * log n * max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t) else 0 with hF
  have hint : ∀ n, Integrable (F n) (volume.restrict (Set.Ioi 0)) := by
    intro n
    by_cases hn : n.Prime
    · have h := (w277536 (log_natCast_nonneg n) hw0).const_mul
        ((a n * log n : ℝ) : ℂ)
      refine h.congr (Eventually.of_forall fun t => ?_)
      simp only [hF, hn, ↓reduceIte]
      push_cast
      ring
    · simp only [hF, hn, ↓reduceIte]
      exact integrable_zero _ _ _
  have hnorm : ∀ n, ∫ t, ‖F n t‖ ∂(volume.restrict (Set.Ioi 0)) =
      if n.Prime then a n * log n * rexp (-(w.re * log n)) / w.re ^ 2 else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have w167635 : ∀ t : ℝ, ‖((a n * log n * max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t)‖ =
          a n * log n * (max (t - log n) 0 * rexp (-(w.re * t))) := by
        intro t
        rw [norm_mul, w075688, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (ha n) (log_natCast_nonneg n))
            (le_max_right _ _)), mul_assoc]
      simp_rw [w167635]
      rw [integral_const_mul, w795035 (log_natCast_nonneg n) hw0]
      ring
    · simp [hF, hn]
  have hsum : Summable fun n => ∫ t, ‖F n t‖ ∂(volume.restrict (Set.Ioi 0)) := by
    simp_rw [hnorm]
    refine ((w356768 hw).div_const (w.re ^ 2)).of_nonneg_of_le
      (fun n => ?_) (fun n => ?_)
    · split_ifs
      · exact div_nonneg (mul_nonneg (mul_nonneg (ha n) (log_natCast_nonneg n)) (exp_pos _).le)
          (sq_nonneg _)
      · exact le_rfl
    · split_ifs with hn
      · rw [rpow_def_of_pos (by exact_mod_cast hn.pos)]
        have h1 : a n * log n * rexp (-(w.re * log n)) ≤ log n * rexp (log n * -w.re) := by
          rw [show log (n : ℝ) * -w.re = -(w.re * log n) by ring]
          have := mul_nonneg (log_natCast_nonneg n) (exp_pos (-(w.re * log n))).le
          nlinarith [ha' n, ha n]
        exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
      · exact div_nonneg (mul_nonneg (log_natCast_nonneg n)
          (rpow_nonneg (Nat.cast_nonneg n) _)) (sq_nonneg _)
  have hex := integral_tsum_of_summable_integral_norm hint hsum
  have w167635 : ∀ t : ℝ, ∑' n, F n t =
      (w006301 a (exp t) : ℂ) * Complex.exp (-w * t) := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt (exp t)
    have hz : ∀ n ∉ Finset.Ioc 0 N, F n t = 0 := by
      intro n hn
      simp only [hF]
      split_ifs with hp
      · have hn1 : N < n := by
          simp only [Finset.mem_Ioc, not_and, not_le] at hn
          exact hn hp.pos
        have hlt : t < log n := by
          rw [lt_log_iff_exp_lt (by exact_mod_cast hp.pos)]
          have h1 : (N : ℝ) < n := by exact_mod_cast hn1
          linarith
        rw [max_eq_right (by linarith), mul_zero, Complex.ofReal_zero, zero_mul]
      · rfl
    rw [tsum_eq_sum hz, w250881 a (N := N) (by linarith),
      Complex.ofReal_sum, Finset.sum_mul, w943650, Finset.sum_filter]
  have w548380 : ∀ n, ∫ t, F n t ∂(volume.restrict (Set.Ioi 0)) =
      if n.Prime then (a n * log n : ℂ) * (n : ℂ) ^ (-w) * (w ^ 2)⁻¹ else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have w575759 : ∀ t : ℝ, ((a n * log n * max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t) =
          ((a n * log n : ℝ) : ℂ) * (((max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t)) :=
        fun t => by push_cast; ring
      simp_rw [w575759]
      rw [integral_const_mul, w440973 (log_natCast_nonneg n) hw0]
      have w143865 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne_zero
      rw [Complex.cpow_def_of_ne_zero w143865, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (Nat.cast_nonneg n), mul_comm _ (-w)]
      push_cast
      ring
    · simp [hF, hn]
  calc ∫ t in Set.Ioi (0 : ℝ), (w006301 a (exp t) : ℂ) * Complex.exp (-w * t)
      = ∫ t in Set.Ioi (0 : ℝ), ∑' n, F n t := by simp_rw [w167635]
    _ = ∑' n, ∫ t in Set.Ioi (0 : ℝ), F n t := hex.symm
    _ = ∑' n : ℕ, if n.Prime then (a n * log n : ℂ) * (n : ℂ) ^ (-w) * (w ^ 2)⁻¹ else 0 :=
        tsum_congr w548380
    _ = ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) * (w ^ 2)⁻¹ :=
        (w543496 fun n => (a n * log n : ℂ) * (n : ℂ) ^ (-w) * (w ^ 2)⁻¹).symm
    _ = (w ^ 2)⁻¹ * ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) := by
        rw [tsum_mul_right, mul_comm]

end w883580
