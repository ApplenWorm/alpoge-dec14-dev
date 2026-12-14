import P.M66940

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092.w494574.v383891

open w738162 (w262670)

private lemma w888567 : Real.log 50 < 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc (50 : ℝ) < 2.7182818283 ^ 4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4

theorem w777563 : w825499 := by
  intro w618899 hfin hinf F _ _ g n m A χ h hg hm w473837 hh
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, w760883, hsum⟩ := hh
  intro η θ hη hθ w707120
  obtain ⟨w752375, r, hr, w496692⟩ := w618899 F E
  have hI : ∀ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      ((η (w.comap (algebraMap F E))).coeff 0)) ≤ w.mult * (m * Real.log 50 - m * Real.log (w (μ w))) := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨ι, hι⟩ := hμ w
    have hσ : InfinitePlace.mk (w.embedding.comp (algebraMap F E)) = w.comap (algebraMap F E) := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    have hdisc : w405005 g χ (InfinitePlace.mk w.embedding).1 ι (μ w) := by rwa [InfinitePlace.mk_embedding]
    have hb := hinf F E g n m A χ w.embedding ι (μ w) (η (w.comap (algebraMap F E))) hg hm w473837 hdisc
      (hη _).1 ((hη _).2.2 _ hσ)
    rw [map_mul, map_pow, norm_mul, norm_pow, InfinitePlace.norm_embedding_eq,
      InfinitePlace.norm_embedding_eq] at hb
    have h1 : 0 < w (μ w) := InfinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E ((η (w.comap (algebraMap F E))).coeff 0)) :=
      InfinitePlace.pos_iff.2 ((map_ne_zero _).2 (hη _).2.1)
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow, Real.log_pow] at hl
    rw [InfinitePlace.comap_apply]
    linarith
  have hF : ∀ w : FinitePlace E, Real.log (w (algebraMap F E ((θ (r w)).coeff 0))) ≤
      -(m * Real.log (w (ν w))) := by
    intro w
    obtain ⟨ι, hι⟩ := hν w
    have hb := hfin F E g n m A χ (r w).1 w ι (ν w) (θ (r w)) hg hm w473837 (fun x => hr w x) hι (hθ (r w)).1
      (hθ (r w)).2.2
    have h1 : 0 < w (ν w) := FinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E ((θ (r w)).coeff 0)) :=
      FinitePlace.pos_iff.2 ((map_ne_zero _).2 (hθ (r w)).2.1)
    have hb' : w (ν w) ^ m * w (algebraMap F E ((θ (r w)).coeff 0)) ≤ 1 := by
      simpa only [show ∀ x : E, w x = w.1 x from fun _ => rfl, map_mul, map_pow] using hb
    have hl := Real.log_le_log (by positivity) hb'
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow, Real.log_one] at hl
    linarith
  obtain ⟨hfinite, hfeq⟩ := w496692 (fun v => (θ v).coeff 0) w707120
  have hsupp : ∀ {ι : Type} (f : ι → ℝ) (s : Set ι), s.Finite → (∀ i ∉ s, f i = 0) →
      Function.HasFiniteSupport f := fun f s hs hf =>
    hs.subset (Function.support_subset_iff'.2 hf)
  have w644671 : ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E ((θ (r w)).coeff 0))) ≤
      -(m * ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) := by
    rw [mul_finsum, ← finsum_neg_distrib]
    refine finsum_le_finsum (hsupp _ _ hfinite fun w hw => ?_) (hsupp _ _ w760883 fun w hw => ?_) hF
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
  have w697143 : ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      ((η (w.comap (algebraMap F E))).coeff 0)) ≤
      m * Real.log 50 * finrank ℚ E - m * ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) := by
    refine (Finset.sum_le_sum fun w _ => hI w).trans_eq ?_
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have w624264 := w752375 fun v => Real.log (v ((η v).coeff 0))
  have w795580 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul]
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
  have w371883 : (m : ℝ) * -(∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ m * (finrank F E * h) :=
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
  have h4 : 0 ≤ (m : ℝ) * finrank F E * finrank ℚ F * (4 - Real.log 50) := by
    have := w888567
    have : (0 : ℝ) ≤ m * finrank F E * finrank ℚ F := by positivity
    nlinarith
  rw [w795580] at w697143
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

end w439130.w705092.w494574.v383891
