import P.M99866

noncomputable section
namespace w439130.w000119
open NumberField Module w439130.v896959 w439130.F

section
variable {F : Type} [Field F] [NumberField F]

private lemma w201261 (x : 𝓞 F) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp [Nat.cast_natAbs, Int.cast_abs]

private lemma w072144 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 0 < (Ideal.absNorm I : ℝ) := by
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

private lemma w747631 (s : ℝ) :
    ∏ w : InfinitePlace F, Real.exp s ^ w.mult = Real.exp (finrank ℚ F * s) := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]

private lemma w658724 (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

private lemma w326357 (f : InfinitePlace F → ℝ) (hf : ∀ w, 0 < f w) :
    ∏ w : InfinitePlace F, f w ^ w.mult =
      Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (f w)) := by
  rw [← Real.exp_log (Finset.prod_pos fun w _ => pow_pos (hf w) _),
    Real.log_prod fun w _ => (pow_pos (hf w) _).ne']
  simp_rw [Real.log_pow]

end

theorem w178289 : w165497 := by
  unfold w165497 w340264
  intro w475662 w254772 F _ _ a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hwb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => InfinitePlace.pos_iff.2 hbF
  have w931902 : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) :=
    fun w => lt_of_lt_of_le (hwb w) (le_max_right _ _)
  obtain ⟨I, hI⟩ := (Ideal.dvd_iff_le).2
    (Ideal.span_mono (by simp) : Ideal.span {b} ≤ Ideal.span {a, b})
  have w156631 : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have w214098 : I ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hI; exact w156631 hI
  have w173942 : Ideal.span {a, b} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hI; exact w156631 hI
  have w754444 : ∀ y ∈ I, ∃ z : 𝓞 F, z * b = y * a := by
    intro y hy
    have hmem : a * y ∈ Ideal.span {b} := by
      rw [hI]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    exact ⟨z, by rw [hz, mul_comm]⟩
  have w533056 := w072144 _ w173942
  have hnorm : (Ideal.absNorm I : ℝ) * Ideal.absNorm (Ideal.span {a, b}) =
      ∏ w : InfinitePlace F, w (b : F) ^ w.mult := by
    rw [← w201261, hI, map_mul, Nat.cast_mul, mul_comm]
  have hP := w254772 F a b hb
  have w000496 : ∏ w : InfinitePlace F, max (w (a : F)) (w (b : F)) ^ w.mult =
      Real.exp (finrank ℚ F * w351061.ht ((a : F) / b)) * Ideal.absNorm (Ideal.span {a, b}) := by
    rw [w326357 _ w931902, ← hP, Real.exp_add, Real.exp_log w533056]
  set t : InfinitePlace F → ℝ := fun w =>
    w (b : F) * Real.exp (w351061.ht ((a : F) / b)) / max (w (a : F)) (w (b : F)) with ht
  have w217079 : ∀ w, 0 < t w := fun w => div_pos (mul_pos (hwb w) (Real.exp_pos _)) (w931902 w)
  have w728137 : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult := by
    apply le_of_eq
    simp only [ht, div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [w747631, w000496, ← hnorm]
    have := (Real.exp_pos (finrank ℚ F * w351061.ht ((a : F) / b))).ne'
    field_simp
  obtain ⟨μ, w590971, hμ0, w953384⟩ := w475662 F I w214098 t w217079 w728137
  obtain ⟨a₁, ha₁⟩ := w754444 μ w590971
  have w192586 : (μ : F) ≠ 0 := by exact_mod_cast hμ0
  have w414545 : ∀ w : InfinitePlace F, 0 < w (μ : F) := fun w => InfinitePlace.pos_iff.2 w192586
  have w225198 : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      w351061.ht ((a : F) / b) + w627752 F := by
    intro w
    have hmul : w (a₁ : F) * w (b : F) = w (μ : F) * w (a : F) := by
      have := congrArg (fun x : 𝓞 F => w (x : F)) ha₁
      simpa using this
    have w852743 : max (w (a₁ : F)) (w (μ : F)) * w (b : F) =
        w (μ : F) * max (w (a : F)) (w (b : F)) := by
      rw [max_mul_of_nonneg _ _ (hwb w).le, mul_max_of_nonneg _ _ (w414545 w).le, hmul]
    have key : max (w (a₁ : F)) (w (μ : F)) * w (b : F) ≤
        Real.exp (w351061.ht ((a : F) / b) + w627752 F) * w (b : F) := by
      rw [w852743]
      calc w (μ : F) * max (w (a : F)) (w (b : F))
          ≤ Real.exp (w627752 F) * t w * max (w (a : F)) (w (b : F)) :=
            mul_le_mul_of_nonneg_right (w953384 w) (w931902 w).le
        _ = Real.exp (w351061.ht ((a : F) / b) + w627752 F) * w (b : F) := by
            have := (w931902 w).ne'
            simp only [ht, Real.exp_add]
            field_simp
    have hle := le_of_mul_le_mul_right key (hwb w)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le (w414545 w) (le_max_right _ _))]
    exact hle
  refine ⟨a₁, μ, hμ0, ha₁, w225198, ?_⟩
  have hq : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff w192586 hbF]
    have : (a₁ : F) * b = μ * a := by exact_mod_cast ha₁
    rw [this, mul_comm]
  have hP2 := w254772 F a₁ μ hμ0
  rw [hq] at hP2
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      finrank ℚ F * (w351061.ht ((a : F) / b) + w627752 F) := by
    rw [← w658724]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (w225198 w) (Nat.cast_nonneg _)
  linarith

end w439130.w000119
