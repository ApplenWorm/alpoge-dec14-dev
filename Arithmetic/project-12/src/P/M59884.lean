import P.M03121

namespace w439130.w559789.Field
open MvPolynomial w439130.w559789.w451509 NumberField Height Module

theorem w049934 {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (c : Fin 4 → Fin 3 → ℤ) (x y : R) (k : Fin 4) :
    i (v957874 c 1 x y k) = v957874 c 1 (i x) (i y) k := by simp [v957874]

theorem w149298 {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) {Ψ : MvPolynomial (Fin 2) ℤ} {x y : R}
    (h : aeval ![x, y] Ψ = 0) : aeval ![i x, i y] Ψ = 0 := by
  have := congrArg i.toIntAlgHom h
  rw [map_zero, comp_aeval_apply] at this
  convert this using 3
  ext k; fin_cases k <;> rfl

theorem w849280 {n J : ℕ} (hn : 3 ≤ n) : 2 * (J + w354734 n) ^ 6 + (J + w354734 n) ^ 3 + w354734 n + (3 * n + 2) + 20 ≤ (J + w354734 n) ^ 7 := by
  have a : 9 * n ≤ w354734 n := Nat.le_self_pow (by norm_num) _
  have b : J + w354734 n ≤ (J + w354734 n) ^ 6 := Nat.le_self_pow (by norm_num) _
  have c : (J + w354734 n) ^ 3 ≤ (J + w354734 n) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have d : (J + w354734 n) ^ 6 * 6 ≤ (J + w354734 n) ^ 7 := Nat.mul_le_mul_left _ (by omega)
  omega

theorem w739288 : w893810 := by
  intro e C G G' A hT hL w512847 hC hU h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 w754179 w206190 h12 F _ _ s p
  refine or_iff_not_imp_left.2 fun no => ?_
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have w579066 : 0 ≤ w611714 s := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have sh := h2 F (e 3)
  have w074350 : 3 ≤ (e 3 + 3) ^ 3 := (Nat.le_add_left 3 _).trans (Nat.le_self_pow (by norm_num) _)
  generalize (e 3 + 3) ^ 3 = n at sh w074350 ⊢
  have w502376 : (5 : ℝ) ≤ v258725 n := by exact_mod_cast (by unfold v258725; omega : 5 ≤ v258725 n)
  have num : (2 * (w771071 G n + w354734 n) ^ 6 + (w771071 G n + w354734 n) ^ 3 + w354734 n + (3 * n + 2) + 20 : ℝ) ≤ (w771071 G n + w354734 n) ^ 7 := by
    exact_mod_cast w849280 w074350
  unfold bound
  generalize hS : ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (finrank ℚ F * w771071 G n + 1)).sup fun p =>
    A p.1 (w123713 n) p.2 (2 * v258725 n)) = S
  suffices h : logHeight s ≤ 2 * v258725 n * w611714 s + (5 * C 3 (finrank ℚ F) + finrank ℚ F * (2 * v258725 n * S *
      (1 + G' (finrank ℚ F * w771071 G n) * (1 + w771071 G n)))) * (1 + Real.log |(discr F : ℝ)|) +
      finrank ℚ F * (2 * (w771071 G n + w354734 n) ^ 6 + (w771071 G n + w354734 n) ^ 3 + w354734 n + (3 * n + 2) + 20) by
    have a := mul_le_mul_of_nonneg_left num d0.le
    have b : (0 : ℝ) ≤ finrank ℚ F * (w771071 G n + w354734 n) ^ 7 * Real.log |(discr F : ℝ)| := by positivity
    push_cast; linarith
  have p1 : (0 : ℝ) ≤ C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  have p2 : (0 : ℝ) ≤ finrank ℚ F * (v258725 n * S * (1 + G' (finrank ℚ F * w771071 G n) * (1 + w771071 G n))) *
    (1 + Real.log |(discr F : ℝ)|) := by positivity
  have w042049 : (0 : ℝ) ≤ finrank ℚ F * (w771071 G n + w354734 n) ^ 6 := by positivity
  have w182631 : (0 : ℝ) ≤ finrank ℚ F * (w771071 G n + w354734 n) ^ 3 := by positivity
  have w682313 : (0 : ℝ) ≤ finrank ℚ F * w354734 n := by positivity
  have w734003 : (0 : ℝ) ≤ finrank ℚ F * n := by positivity
  have w868376 := mul_le_mul_of_nonneg_right w502376 w579066
  obtain ⟨H, H0, hH, hs⟩ | h := h1 e C hT F s p
  swap
  · linarith
  obtain ⟨Ψ, c, b, x, y, fr⟩ := sh H s H0 hH hs p
  obtain ⟨f, w942729, w321856⟩ := h3 F n Ψ c s b x y fr
  obtain ⟨c1, c2⟩ := h12 F n Ψ c s b x y fr
  have hx : logHeight₁ x = finrank ℚ F * ht x := (mul_div_cancel₀ _ d0.ne').symm
  by_cases z : Polynomial.aeval x f = 0
  · have := mul_le_mul_of_nonneg_left (c2 f w942729 z) d0.le
    linarith
  obtain ⟨r, hr, Φ, hΦ, part⟩ := h4 F n Ψ c s b x y fr f w942729 w321856
  obtain ⟨E, _, _, w392112, r', -, Φ', w763155, cert⟩ := w376869 F n Ψ c s b x y fr G f w512847 w942729 ⟨r, hr, Φ, hΦ, fun j => by
    obtain ⟨L, _, _, X, Y, P⟩ := part j
    refine w911673 _ _ _ _ L X Y P ((h5 _ _ _ _ L X Y P).resolve_right fun o => no ?_)
    have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
    refine h7 F n Ψ c s b x y fr (AlgebraicClosure L) (algebraMap L _ X) (algebraMap L _ Y)
      ((transcendental_algebraMap_iff (algebraMap L _).injective).2 (P.field.2.1.of_tower_top ℚ))
      (w149298 _ ?_) (funext (w049934 (algebraMap L (AlgebraicClosure L)) c X Y) ▸ o)
    rw [← aeval_map_algebraMap ℂ, algebraMap_int_eq, ← hΦ, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) P.field.2.2.2.1⟩
  obtain ⟨M, _, _, i, i', sM⟩ := hC _ F E (Nat.mul_le_mul_left _ w392112.1)
  have w524152 : Frame n Ψ c (i ∘ s) (i b) (i x) (i y) := ⟨fr.size, fr.w403806, fr.inf, fr.sum, fr.w069986,
    ⟨⟨by simp only [Function.comp_apply, ← map_sum, p.1, map_zero], fun k => (map_ne_zero i).2 (p.2.1 k),
      fun j k h => by simpa only [Function.comp_apply, ← map_add] using (map_ne_zero i).2 (p.2.2 j k h)⟩,
      fun k => by rw [Function.comp_apply, fr.point.2.1, map_mul, w049934], w149298 i fr.point.2.2⟩⟩
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, eval ![i x, i y] (map i' (Φ' j)) = 0 := by
    rw [← Finset.prod_eq_zero_iff, ← map_prod, ← map_prod, w763155, map_map, eval_map,
      RingHom.ext_int (i'.comp _) (algebraMap ℤ M)]
    exact w524152.point.2.2
  have w966821 : Polynomial.aeval (i x) f ≠ 0 := by
    rw [show Polynomial.aeval (i x) f = i (Polynomial.aeval x f) from Polynomial.aeval_algHom_apply i.toIntAlgHom x f]
    exact (map_ne_zero i).2 z
  have w269440 := w206190 M n Ψ c _ _ _ _ w524152 (w771071 G n) f _ w942729 hj (w004267 n c f E M i' _ _ _ (fun q hq => (hU E M i' q).trans_le
    ((div_le_self (zero_le_logHeight₁ q) (by exact_mod_cast finrank_pos)).trans hq)) (cert j)) w966821
  have ae : Polynomial.aeval (i x) (f.map (Int.castRingHom ℚ)) = Polynomial.aeval (i x) f :=
    Polynomial.aeval_map_algebraMap ℚ _ f
  have ln := hL f w942729.1 (w123713 n) _ (2 * v258725 n) w942729.2.2 M rfl (i x) (ae ▸ w966821)
  rw [ae, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at ln
  rw [hU F M i x] at w269440 ln
  rcases w269440 with w269440 | w269440
  · have := mul_le_mul_of_nonneg_left w269440 d0.le
    linarith
  have w234606 : 0 ≤ Real.log |(discr M : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero M))
  have a1 : (A f.natDegree (w123713 n) (finrank ℚ M) (2 * v258725 n) : ℝ) * (1 + Real.log |(discr M : ℝ)|) ≤
      S * ((1 + G' (finrank ℚ F * w771071 G n) * (1 + w771071 G n)) * (1 + Real.log |(discr F : ℝ)|)) := by
    refine mul_le_mul (Nat.cast_le.2 (hS ▸ Finset.le_sup (f := fun p : ℕ × ℕ => A p.1 (w123713 n) p.2 (2 * v258725 n))
      (b := (f.natDegree, finrank ℚ M)) (Finset.mem_product.2 ⟨Finset.mem_range_succ_iff.2 w942729.2.1,
        Finset.mem_range_succ_iff.2 sM.1⟩))) ?_ (by positivity) (by positivity)
    have g : (0 : ℝ) ≤ G' (finrank ℚ F * w771071 G n) := by positivity
    have a := mul_le_mul_of_nonneg_left w392112.2 g
    have b : (0 : ℝ) ≤ G' (finrank ℚ F * w771071 G n) * w771071 G n * Real.log |(discr F : ℝ)| := by positivity
    have := sM.2
    linarith
  have w314287 : (0 : ℝ) ≤ v258725 n := by positivity
  have a2 := mul_le_mul_of_nonneg_left (ln.trans (add_le_add le_rfl a1)) w314287
  have a3 := mul_le_mul_of_nonneg_left (w754179 F M i s p.2.1) w314287
  have w560602 : (v258725 n : ℝ) * (1 / (((2 * v258725 n : ℕ) : ℝ) + 1)) * ht x ≤ 1 / 2 * ht x :=
    mul_le_mul_of_nonneg_right (by rw [mul_one_div, div_le_iff₀ (by positivity)]; push_cast; linarith)
      (div_nonneg (zero_le_logHeight₁ x) d0.le)
  rw [mul_div_assoc, mul_div_assoc] at w269440
  have w531508 : ht x ≤ 2 * (v258725 n * (w611714 s / finrank ℚ F)) + 2 * (w771071 G n + w354734 n) ^ 6 + 2 * (v258725 n * (S *
      ((1 + G' (finrank ℚ F * w771071 G n) * (1 + w771071 G n)) * (1 + Real.log |(discr F : ℝ)|)))) := by linarith
  have w142267 := mul_le_mul_of_nonneg_left w531508 d0.le
  have a7 : finrank ℚ F * (v258725 n * (w611714 s / finrank ℚ F)) = v258725 n * w611714 s := by field_simp
  linarith

end w439130.w559789.Field
