import P.M31198

noncomputable section

namespace w439130.w705092.w541206.w911996.w122405

theorem w555494 (w518406 : w332347) {L K : Type} [Field L] [Field K] [Algebra L K]
    (V : ValuationSubring K) {g : ℕ} (hg : 0 < g) (y z : K) (w : L) (hw : w ≠ 0) (G : MvPolynomial (Fin 2) L)
    (hG : ∀ m ∈ G.support, m 0 * (2 * g) + m 1 * (2 * g + 1) < 2 * g * (2 * g + 1) ∧
      V.valuation (algebraMap L K (G.coeff m)) < 1)
    (hrel : z ^ (2 * g) - y ^ (2 * g + 1) + MvPolynomial.eval ![y, z] (G.map (algebraMap L K)) = 0)
    (hy : 1 ≤ V.valuation y) (hyw : V.valuation y ^ (2 * g + 1) = V.valuation (algebraMap L K w) ^ (2 * g))
    (hz : V.valuation (z / algebraMap L K w - 1) < 1) (h2g : V.valuation ((2 * g : ℕ) : K) = 1)
    (htop : IntermediateField.adjoin L {y, z} = ⊤) :
    ∀ h ∈ V, ∃ q ∈ IntermediateField.adjoin L {y}, V.valuation (h - q) < 1 := by
  classical
  set v := V.valuation with w826706
  set w' := algebraMap L K w with w773162
  have hw0 : w' ≠ 0 := by rw [w773162]; exact (map_ne_zero _).mpr hw
  have w167477 : v w' ≠ 0 := by rw [w826706]; exact (Valuation.ne_zero_iff _).mpr hw0
  set u := z / w' with w657862
  have hzu : z = w' * u := by rw [w657862]; field_simp
  have hu1 : v u = 1 := by
    have := Valuation.map_one_add_of_lt v hz
    rwa [add_sub_cancel] at this
  set c : (Fin 2 →₀ ℕ) → K := fun m => algebraMap L K (G.coeff m) * y ^ (m 0) * w' ^ (m 1) / w' ^ (2 * g)
    with w839225
  have hbound : ∀ m ∈ G.support, v (y ^ (m 0) * w' ^ (m 1) / w' ^ (2 * g)) ≤ 1 := by
    intro m hm
    have hwt := (hG m hm).1
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow]
    have hpos : (0 : _) < v w' ^ (2 * g) := by
      exact lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero _ w167477))
    rw [div_le_one₀ hpos]
    have h2g : 2 * g ≠ 0 := by omega
    refine le_of_pow_le_pow_left₀ h2g zero_le ?_
    calc (v y ^ m 0 * v w' ^ m 1) ^ (2 * g) = v y ^ (m 0 * (2 * g) + m 1 * (2 * g + 1)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, mul_comm (m 1) (2 * g), pow_mul (v w') (2 * g),
            ← hyw, ← pow_mul, mul_comm (2 * g + 1) (m 1)]
      _ ≤ v y ^ (2 * g * (2 * g + 1)) := pow_le_pow_right₀ hy hwt.le
      _ = (v w' ^ (2 * g)) ^ (2 * g) := by rw [mul_comm, pow_mul, hyw]
  have hc : ∀ m ∈ G.support, v (c m) < 1 := by
    intro m hm
    have : c m = algebraMap L K (G.coeff m) * (y ^ (m 0) * w' ^ (m 1) / w' ^ (2 * g)) := by
      rw [w839225]; ring
    rw [this, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hbound m hm)) (hG m hm).2
  set a := y ^ (2 * g + 1) / w' ^ (2 * g) with w692773
  have ha : v a = 1 := by
    rw [w692773, map_div₀, map_pow, map_pow, hyw, div_self (pow_ne_zero _ w167477)]
  set K₁ := IntermediateField.adjoin L {y} with hK₁
  let y₁ : K₁ := ⟨y, IntermediateField.mem_adjoin_simple_self L y⟩
  let w₁ : K₁ := algebraMap L K₁ w
  let F : Polynomial K₁ := Polynomial.X ^ (2 * g) - Polynomial.C (y₁ ^ (2 * g + 1) / w₁ ^ (2 * g)) +
    ∑ m ∈ G.support, Polynomial.C (algebraMap L K₁ (G.coeff m) * y₁ ^ (m 0) * w₁ ^ (m 1) / w₁ ^ (2 * g)) *
      Polynomial.X ^ (m 1)
  have hy₁ : algebraMap K₁ K y₁ = y := rfl
  have hw₁ : algebraMap K₁ K w₁ = w' := by
    rw [w773162]; exact (IsScalarTower.algebraMap_apply L K₁ K w).symm
  have hG₁ : ∀ m, algebraMap K₁ K (algebraMap L K₁ (G.coeff m)) = algebraMap L K (G.coeff m) := fun m =>
    (IsScalarTower.algebraMap_apply L K₁ K _).symm
  set F₀ : Polynomial K := Polynomial.X ^ (2 * g) - Polynomial.C a +
    ∑ m ∈ G.support, Polynomial.C (c m) * Polynomial.X ^ (m 1) with hF₀
  have w428092 : F.map (algebraMap K₁ K) = F₀ := by
    simp only [F, F₀, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul, map_div₀, map_mul, map_pow, hy₁, hw₁, hG₁, w692773, w839225]
  have w800715 : ∀ m ∈ G.support, m 1 < 2 * g := by
    intro m hm
    have := (hG m hm).1
    by_contra h
    push Not at h
    nlinarith
  have hmonic : F.Monic := by
    have w795580 : (- Polynomial.C (y₁ ^ (2 * g + 1) / w₁ ^ (2 * g)) + ∑ m ∈ G.support,
        Polynomial.C (algebraMap L K₁ (G.coeff m) * y₁ ^ (m 0) * w₁ ^ (m 1) / w₁ ^ (2 * g)) *
          Polynomial.X ^ (m 1)).degree < (Polynomial.X ^ (2 * g) : Polynomial K₁).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · rw [Polynomial.degree_neg]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (show 0 < 2 * g by omega))
      · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        rw [Finset.sup_lt_iff (by exact WithBot.bot_lt_coe _)]
        intro m hm
        exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast w800715 m hm)
    have : F = Polynomial.X ^ (2 * g) + (- Polynomial.C (y₁ ^ (2 * g + 1) / w₁ ^ (2 * g)) + ∑ m ∈ G.support,
        Polynomial.C (algebraMap L K₁ (G.coeff m) * y₁ ^ (m 0) * w₁ ^ (m 1) / w₁ ^ (2 * g)) *
          Polynomial.X ^ (m 1)) := by
      simp only [F]; ring
    rw [this]
    exact (Polynomial.monic_X_pow _).add_of_left w795580
  have hcoeff : ∀ i, algebraMap K₁ K (F.coeff i) ∈ V := by
    intro i
    rw [← Polynomial.coeff_map, w428092]
    have hl : F₀ ∈ Polynomial.liftsRing V.subtype := by
      refine add_mem (sub_mem ?_ ?_) (sum_mem fun m hm => mul_mem ?_ ?_)
      · exact pow_mem ((Polynomial.lifts_iff_liftsRing _ _).mp (Polynomial.X_mem_lifts _)) _
      · exact (Polynomial.lifts_iff_liftsRing _ _).mp (Polynomial.C_mem_lifts V.subtype
          ⟨a, (V.valuation_le_one_iff _).mp ha.le⟩)
      · exact (Polynomial.lifts_iff_liftsRing _ _).mp (Polynomial.C_mem_lifts V.subtype
          ⟨c m, (V.valuation_le_one_iff _).mp (hc m hm).le⟩)
      · exact pow_mem ((Polynomial.lifts_iff_liftsRing _ _).mp (Polynomial.X_mem_lifts _)) _
    obtain ⟨x, hx⟩ := (Polynomial.lifts_iff_coeff_lifts F₀).mp ((Polynomial.lifts_iff_liftsRing _ _).mpr hl) i
    rw [← hx]; exact x.2
  have w432456 : Polynomial.aeval u F = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, w428092]
    simp only [F₀, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul]
    have w881007 := hrel
    rw [MvPolynomial.eval_eq'] at w881007
    have w503105 : w' ^ (2 * g) ≠ 0 := pow_ne_zero _ hw0
    have key : w' ^ (2 * g) * (u ^ (2 * g) - a + ∑ m ∈ G.support, c m * u ^ (m 1)) = 0 := by
      rw [← w881007, mul_add, mul_sub, Finset.mul_sum, hzu]
      simp only [MvPolynomial.coeff_map, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        w692773, w839225]
      rw [MvPolynomial.support_map_of_injective _ (algebraMap L K).injective]
      congr 1
      · field_simp
        ring
      · refine Finset.sum_congr rfl fun m _ => ?_
        field_simp
        ring
    exact (mul_eq_zero.mp key).resolve_left w503105
  have hderiv : v (Polynomial.aeval u (Polynomial.derivative F)) = 1 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map, w428092]
    simp only [F₀, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C, Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow, sub_zero,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_finsetSum]
    have w137697 : v (((2 * g : ℕ) : K) * u ^ (2 * g - 1)) = 1 := by
      rw [map_mul, map_pow, hu1, one_pow, mul_one]; exact_mod_cast h2g
    have w740289 : v (∑ m ∈ G.support, c m * ((m 1 : ℕ) : K) * u ^ (m 1 - 1)) < 1 := by
      refine Valuation.map_sum_lt v one_ne_zero fun m hm => ?_
      rw [map_mul, map_mul, map_pow, hu1, one_pow, mul_one]
      have hn : v ((m 1 : ℕ) : K) ≤ 1 := (V.valuation_le_one_iff _).mpr (natCast_mem V _)
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hn) (hc m hm)
    rw [← w137697] at w740289 ⊢
    convert Valuation.map_add_eq_of_lt_left v w740289 using 2
  have w729750 : IntermediateField.adjoin K₁ {u} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin L {y, z} := by rw [htop]; trivial
    have hle : IntermediateField.adjoin L {y, z} ≤ (IntermediateField.adjoin K₁ {u}).restrictScalars L := by
      rw [IntermediateField.adjoin_le_iff]
      intro t ht
      rcases ht with rfl | rfl
      · exact IntermediateField.algebraMap_mem _ y₁
      · rw [hzu]
        exact mul_mem (by rw [← hw₁]; exact IntermediateField.algebraMap_mem _ w₁)
          (IntermediateField.subset_adjoin K₁ {u} rfl)
    exact hle hx
  have hres := w518406 K₁ K V u F w729750 hmonic hcoeff w432456 hderiv hz
  intro h hh
  obtain ⟨q, hq⟩ := hres h hh
  exact ⟨algebraMap K₁ K q, q.2, hq⟩

end w439130.w705092.w541206.w911996.w122405
