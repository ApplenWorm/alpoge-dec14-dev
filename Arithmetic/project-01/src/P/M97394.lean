import Mathlib

noncomputable section

open MeasureTheory Metric Set

namespace w439130.w772194.w899319

private theorem w364017 (n : ℕ) : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

theorem w322461 {n : ℕ} (f : (Fin n → ℂ) → ENNReal) (a : Fin n → ℂ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ z in ball a t, f z = ENNReal.ofReal (t ^ (2 * n)) * ∫⁻ ζ in ball 0 1, f (a + t • ζ) := by
  set e : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
    ((Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addLeft a)).toMeasurableEquiv with he
  have w164567 : ∀ ζ, e ζ = a + t • ζ := fun ζ => rfl
  have w428092 : (volume : Measure (Fin n → ℂ)).map e = ENNReal.ofReal ((t ^ (2 * n))⁻¹) • volume := by
    have h1 : (volume : Measure (Fin n → ℂ)).map e =
        ((volume : Measure (Fin n → ℂ)).map (fun x => t • x)).map (fun x => a + x) := by
      rw [Measure.map_map (measurable_const_add a) (measurable_const_smul t)]
      rfl
    rw [h1, Measure.map_addHaar_smul _ ht.ne', Measure.map_smul, map_add_left_eq_self, w364017]
    · congr 2
      rw [abs_of_pos (by positivity)]
    · exact (measurable_const_add a).aemeasurable
  have hpre : e ⁻¹' ball a t = ball 0 1 := by
    ext ζ
    simp only [mem_preimage, w164567, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    constructor
    · intro h; nlinarith [norm_nonneg ζ]
    · intro h; nlinarith [norm_nonneg ζ]
  have hvol : (volume : Measure (Fin n → ℂ)) =
      ENNReal.ofReal (t ^ (2 * n)) • (volume : Measure (Fin n → ℂ)).map e := by
    rw [w428092, smul_smul, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one, one_smul]
  calc ∫⁻ z in ball a t, f z
      = ∫⁻ z in ball a t, f z ∂(ENNReal.ofReal (t ^ (2 * n)) • (volume : Measure (Fin n → ℂ)).map e) := by
        rw [← hvol]
    _ = ENNReal.ofReal (t ^ (2 * n)) * ∫⁻ z in ball a t, f z ∂((volume : Measure (Fin n → ℂ)).map e) := by
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal (t ^ (2 * n)) * ∫⁻ ζ in ball 0 1, f (a + t • ζ) := by
        rw [e.restrict_map, lintegral_map_equiv, hpre]
        rfl

private theorem w903723 {x K : ℝ} {M : ℕ} (hx : |x| < K) (hKM : K ≤ M) :
    round x ∈ Finset.Icc (-(M : ℤ)) M := by
  have h := abs_sub_round x
  rw [abs_le] at h
  rw [abs_lt] at hx
  have hlo : (-(M : ℝ)) - 1 < (round x : ℝ) := by linarith
  have hhi : (round x : ℝ) < M + 1 := by linarith
  rw [Finset.mem_Icc]
  constructor
  · have : -(M : ℤ) - 1 < round x := by exact_mod_cast hlo
    omega
  · have : round x < (M : ℤ) + 1 := by exact_mod_cast hhi
    omega

private theorem w557174 (u : ℂ) :
    ‖u - ((round u.re : ℤ) + (round u.im : ℤ) * Complex.I : ℂ)‖ < 1 := by
  set w := u - ((round u.re : ℤ) + (round u.im : ℤ) * Complex.I : ℂ)
  have w795422 : w.re = u.re - round u.re := by simp [w]
  have w588651 : w.im = u.im - round u.im := by simp [w]
  have h1 := abs_sub_round u.re
  have h2 := abs_sub_round u.im
  rw [← w795422] at h1
  rw [← w588651] at h2
  have hsq : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hr : w.re * w.re ≤ 1 / 4 := by
    have := abs_le.mp h1; nlinarith
  have hi : w.im * w.im ≤ 1 / 4 := by
    have := abs_le.mp h2; nlinarith
  nlinarith [norm_nonneg w]

theorem w575774 (n : ℕ) (K : ℝ) (hK : 1 ≤ K) : ∃ N : ℕ, (N : ℝ) ≤ (2 * K + 3) ^ (2 * n) ∧
    ∀ t > (0 : ℝ), ∀ y : Fin n → ℂ, ∃ p : Fin N → (Fin n → ℂ), ball y (K * t) ⊆ ⋃ i, ball (p i) t := by
  set M : ℕ := ⌈K⌉₊
  have hKM : K ≤ M := Nat.le_ceil K
  have hM : (M : ℝ) < K + 1 := Nat.ceil_lt_add_one (by linarith)
  set I : Finset (Fin n → ℤ × ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M
  set S : Finset (Fin n → ℂ) := I.image fun k j => ((k j).1 : ℂ) + ((k j).2 : ℂ) * Complex.I
  refine ⟨S.card, ?_, ?_⟩
  · have hcard : (S.card : ℝ) ≤ I.card := by exact_mod_cast Finset.card_image_le
    have hI : I.card = ((2 * M + 1) * (2 * M + 1)) ^ n := by
      simp only [I, Fintype.card_piFinset, Finset.card_product, Int.card_Icc, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      congr 1
      have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
      rw [this]
    rw [hI] at hcard
    calc (S.card : ℝ) ≤ (((2 * M + 1) * (2 * M + 1)) ^ n : ℕ) := hcard
      _ = ((2 * M + 1 : ℝ)) ^ (2 * n) := by push_cast; rw [pow_mul]; ring
      _ ≤ (2 * K + 3) ^ (2 * n) := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
  · intro t ht y
    refine ⟨fun i => y + t • (S.equivFin.symm i : Fin n → ℂ), ?_⟩
    intro z hz
    rw [mem_ball, dist_pi_lt_iff (by positivity)] at hz
    set k : Fin n → ℤ × ℤ := fun j =>
      (round (((z j - y j) / t).re), round (((z j - y j) / t).im)) with hk
    have w678527 : k ∈ I := by
      rw [Fintype.mem_piFinset]
      intro j
      have hj := hz j
      rw [dist_eq_norm] at hj
      have hu : ‖(z j - y j) / t‖ < K := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_lt_iff₀ ht]
        exact hj
      rw [Finset.mem_product]
      exact ⟨w903723 ((Complex.abs_re_le_norm _).trans_lt hu) hKM,
        w903723 ((Complex.abs_im_le_norm _).trans_lt hu) hKM⟩
    set q : Fin n → ℂ := fun j => ((k j).1 : ℂ) + ((k j).2 : ℂ) * Complex.I
    have w569101 : q ∈ S := Finset.mem_image.mpr ⟨k, w678527, rfl⟩
    rw [mem_iUnion]
    refine ⟨S.equivFin ⟨q, w569101⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [mem_ball, dist_pi_lt_iff ht]
    intro j
    rw [dist_eq_norm]
    have h := w557174 ((z j - y j) / t)
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have heq : z j - (y + t • q) j = (t : ℂ) * ((z j - y j) / t - q j) := by
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      field_simp
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc t * ‖(z j - y j) / t - q j‖ < t * 1 := by
          apply mul_lt_mul_of_pos_left _ ht
          simpa [q, k] using h
      _ = t := mul_one t

end w439130.w772194.w899319
