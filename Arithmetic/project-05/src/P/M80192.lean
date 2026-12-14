import P.M37230

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField Module w439130.v896959 w439130.F

namespace w598411

variable {F : Type} [Field F] [NumberField F]

theorem w489605 {R : Type} [CommRing R] {G : MvPolynomial (Fin 2) R} {n : ℕ}
    (hG : G.IsHomogeneous n) (c x y : R) : w009707 G (c * x) (c * y) = c ^ n * w009707 G x y := by
  unfold w009707
  have w573381 : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    funext i
    fin_cases i <;> rfl
  rw [w573381, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : (∑ i ∈ m.support, m i) = n := by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w316282 : 0 ≤ w627752 F := by
  unfold w627752
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

theorem w552000 (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w082730 {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) :
    w168457 x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    simpa using h (InfinitePlace.mk φ)
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold w168457
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) := Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem w915949 {R : Type} [CommRing R] (x y j : R) : Ideal.span {x + j * y, y} = Ideal.span {x, y} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))),
      Ideal.subset_span (by simp)⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, Ideal.subset_span (by simp)⟩
    have h := Ideal.sub_mem (Ideal.span {x + j * y, y})
      (Ideal.subset_span (show x + j * y ∈ ({x + j * y, y} : Set R) by simp))
      (Ideal.mul_mem_left _ j (Ideal.subset_span (show y ∈ ({x + j * y, y} : Set R) by simp)))
    simpa using h

end w598411

open w598411 in
theorem w241496 : w598411 := by
  intro w188411 w285542 w209400 hAlg hCoeff _ F _ _ q G B a b hG hhom hB w297803 hb w107972
  obtain ⟨a₁, μ, hμ, hab, hmax, hnorm⟩ := w188411 F a b hb
  have w192586 : (μ : F) ≠ 0 := by exact_mod_cast hμ
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have w167635 : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff w192586 hbF]
    have h : ((a₁ * b : 𝓞 F) : F) = ((μ * a : 𝓞 F) : F) := by rw [hab]
    push_cast at h
    linear_combination h
  have w800715 := w285542 F a₁ μ hμ (by rw [w167635]; exact hmax)
  rw [w167635] at w800715
  obtain ⟨j, hj, hj0, w462557⟩ := w209400 F q G hG hhom a₁ μ _ w800715
  have w417284 : w009707 G a₁ μ ≠ 0 := by
    intro h0
    have e : μ ^ q * w009707 G a b = b ^ q * w009707 G a₁ μ := by
      rw [← w489605 hhom μ a b, ← w489605 hhom b a₁ μ,
        mul_comm b a₁, hab, mul_comm b μ]
    rw [h0, mul_zero] at e
    exact mul_ne_zero (pow_ne_zero _ hμ) w107972 e
  have hL : 0 ≤ w351061.ht ((a : F) / b) + w627752 F := add_nonneg (w552000 _) w316282
  have hM : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (μ : F)) ≤ Real.exp (w351061.ht ((a : F) / b) + w627752 F) := by
    intro w
    have hpos : 0 < max (w (a₁ : F)) (w (μ : F)) :=
      lt_max_of_lt_right (InfinitePlace.pos_iff.2 w192586)
    exact (Real.log_le_iff_le_exp hpos).1 (hmax w)
  have w627974 : (j : ℝ) ≤ finrank ℚ F + q := by exact_mod_cast hj
  refine ⟨a₁ + j * μ, μ, j, by rw [add_sub_cancel_right]; exact hab, hμ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hAlg (𝓞 F) (j : 𝓞 F) G).2.1 a₁ μ]
    exact w417284
  · rw [(hAlg (𝓞 F) (j : 𝓞 F) G).2.2.1]
    exact hj0
  · intro i
    have h1 := hCoeff F q G B j hhom hB w297803 i
    have h2 : Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log (2 * (finrank ℚ F + q + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q)
    linarith
  · intro w
    push_cast
    exact w462557 w
  · have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by positivity
    refine w082730 (by have := Real.log_nonneg     (by linarith : (1 : ℝ) ≤ finrank ℚ F + q + 1); linarith)
      fun w => ?_
    rw [Real.exp_add, Real.exp_log hn]
    have h1 : w ((a₁ + j * μ : 𝓞 F) : F) ≤ w (a₁ : F) + j * w (μ : F) := by
      push_cast
      calc w ((a₁ : F) + j * μ) ≤ w (a₁ : F) + w ((j : F) * μ) := w.1.add_le _ _
        _ = w (a₁ : F) + j * w (μ : F) := by rw [map_mul, InfinitePlace.map_natCast]
    have ha := (le_max_left _ _).trans (hM w)
    have hm := (le_max_right _ _).trans (hM w)
    have hj' : (j : ℝ) * w (μ : F) ≤ j * Real.exp (w351061.ht ((a : F) / b) + w627752 F) :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg j)
    have he := Real.exp_pos (w351061.ht ((a : F) / b) + w627752 F)
    nlinarith
  · exact w082730 hL fun w => (le_max_right _ _).trans (hM w)
  · rw [w915949]
    exact hnorm

end w439130.w000119
