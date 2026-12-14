import P.M75059
import P.M05402
import P.M21545
import P.M96370

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

theorem w944950 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {w885435 : ℕ → ℕ → ℕ}
    {B : ℕ → ℕ → ℕ} (hA : w283715 A) (hC : w937905 w885435)
    (w546436 : w816185) (w701059 : w689213 B) :
    w691623 fun k H => w905259 A w885435 k (B k H) := by
  intro k H a u hu r hr s β Q w365541 hs m hm
  obtain ⟨K, w768789, iN, σ, τ, w041014, hστ, w394419⟩ := w701059 k H a u hu
  obtain ⟨s', α, P, D, hD0, -, w962674, w982678, w249287⟩ := w394419 r hr
  obtain ⟨w725415, hnr, hconj⟩ := w546436 k H a u hu r hr s' _ _ w249287
  rw [w700324 w365541 w249287]
  have w404064 : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hs' : 0 < s' := by
    obtain ⟨j, -⟩ := w002088 w616125 w365541 w249287 ⟨0, hs⟩
    exact Fin.pos j
  have w396330 : ∀ i, (C (σ D)⁻¹ * (P i).map σ).natDegree = (P i).natDegree := fun i => by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero w404064), Polynomial.natDegree_map]
  have w833455 : ∑ i, ((P i).natDegree + 1) ≤ k := by simpa only [w396330] using w725415
  have w795580 : ∀ i, (P i).natDegree ≤ k := fun i => by
    have := Finset.single_le_sum (f := fun i => (P i).natDegree + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hnk : s' ≤ k := by
    have h1 : ∑ _i : Fin s', (1 : ℕ) ≤ ∑ i, ((P i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hP0 : ∀ i, P i ≠ 0 := fun i h => w249287.2.2.1 i (by simp [h])
  have hα : w792472 α := by
    refine ⟨fun i h => w249287.2.1 i (by simp [h]), fun i j hij p hp h1 => hnr.2 i j hij p hp ?_⟩
    have := congrArg σ h1
    rw [map_pow, map_div₀, map_one] at this
    exact this
  have w184545 : ∀ i, w091271 ((B k H : ℝ) + 1) (α i) := fun i =>
    ⟨(w962674 i).1, fun φ => ((w962674 i).2 φ).trans (by linarith)⟩
  have w513522 : ∀ i j, w091271 ((B k H : ℝ) + 1) ((P i).coeff j) := fun i j =>
    ⟨(w982678 i j).1, fun φ => ((w982678 i j).2 φ).trans (by linarith)⟩
  have w551013 : ∀ i, ‖σ (α i)‖ ≤ w966123 fun i => σ (α i) := fun i => by
    unfold w966123
    have := Finset.le_sup (f := fun i => ‖σ (α i)‖₊) (Finset.mem_univ i)
    exact_mod_cast this
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hs'⟩, Finset.mem_univ _⟩
    fun i => ‖σ (α i)‖₊
  have hR : ∃ i, ‖σ (α i)‖ = w966123 fun i => σ (α i) :=
    ⟨i₀, by unfold w966123; rw [hi₀]; rfl⟩
  set T := ∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = w966123 fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT
  set T' := ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = w966123 fun i => σ (α i)),
    σ ((P i).eval (m : K)) * σ (α i) ^ m with hT'
  have hlt : ‖T'‖ < ‖T‖ :=
    w030389 hA hC σ τ hστ α P hnk w041014 hα hP0 w795580 w184545 w513522 hR w551013 m hm
  have w354342 : (u (w558593 k * m + r) : ℂ) =
      (σ D)⁻¹ * ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m := by
    rw [w249287.2.2.2 m, w321188, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      Polynomial.eval₂_at_natCast]
    ring
  have hsplit : ∑ i, σ ((P i).eval (m : K)) * σ (α i) ^ m = T + T' :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS : ∑ i ∈ w141269 (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m = (σ D)⁻¹ * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_natCast, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    ring
  have w688553 : (∑ i ∈ w141269 (fun i => σ (α i)),
      (C (σ D)⁻¹ * (P i).map σ).eval ((m : ℝ) : ℂ) * σ (α i) ^ m).im = 0 :=
    w537797 w249287.1 hconj (m : ℝ) m
  rw [hS] at w688553
  have hV : w035868 (fun i => σ (α i)) (fun i => C (σ D)⁻¹ * (P i).map σ) m m =
      ((σ D)⁻¹ * T).re := by
    unfold w035868
    rw [hS]
  have hu' : (u (w558593 k * m + r) : ℝ) = ((σ D)⁻¹ * T).re + ((σ D)⁻¹ * T').re := by
    have h := congrArg Complex.re w354342
    rw [hsplit, mul_add, Complex.add_re, Complex.intCast_re] at h
    exact h
  rw [hV, hu']
  have hc : 0 < ‖(σ D)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero w404064)
  have hw : |((σ D)⁻¹ * T').re| < |((σ D)⁻¹ * T).re| := by
    have h1 : |((σ D)⁻¹ * T').re| ≤ ‖(σ D)⁻¹ * T'‖ := Complex.abs_re_le_norm _
    have h2 : ‖(σ D)⁻¹ * T‖ = |((σ D)⁻¹ * T).re| := by
      conv_lhs => rw [show (σ D)⁻¹ * T = ((((σ D)⁻¹ * T).re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp [w688553])]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul] at h1 h2
    calc _ ≤ ‖(σ D)⁻¹‖ * ‖T'‖ := h1
      _ < ‖(σ D)⁻¹‖ * ‖T‖ := mul_lt_mul_of_pos_left hlt hc
      _ = _ := h2
  rcases lt_trichotomy ((σ D)⁻¹ * T).re 0 with h | h | h
  · rw [abs_of_neg h] at hw
    have := (abs_lt.mp hw).2
    exact mul_pos_of_neg_of_neg (by linarith) h
  · rw [h, abs_zero] at hw
    exact absurd hw (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos h] at hw
    have := (abs_lt.mp hw).1
    exact mul_pos (by linarith) h

theorem w065521 (w546436 : w816185)
    (w701059 : w993394) : w276568 := by
  obtain ⟨A, w539986, hA⟩ := w547858
  obtain ⟨w885435, w190810, hC⟩ := w250071
  obtain ⟨B, hBc, hB⟩ := w701059
  exact ⟨fun k H =>
      w905259 (fun n e d t => A (n, e, d, t)) (fun N d => w885435 (N, d)) k (B k H),
    w688035 w539986 w190810 hBc, w944950 hA hC w546436 hB⟩

end w439130.v447140.v204334
