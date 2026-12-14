module
public import P.M77135

@[expose] public section

noncomputable section
namespace w439130.V.w972680

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def w900320 : IntermediateField ℚ K where
  carrier := {z | ∃ a b : MvPolynomial (γ ⊕ ι) ℤ, w021680 c x b ≠ 0 ∧ w021680 c x b * z = w021680 c x a}
  mul_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul]
    linear_combination (w021680 c x b' * z') * h + w021680 c x a * h'
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    linear_combination w021680 c x b' * h + w021680 c x b * h'
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.num : MvPolynomial (γ ⊕ ι) ℤ), (r.den : MvPolynomial (γ ⊕ ι) ℤ), ?_, ?_⟩
    · rw [map_natCast]
      exact Nat.cast_ne_zero.2 r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast, Rat.cast_def]
      have : (r.den : K) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
      field_simp
  inv_mem' := by
    rintro z ⟨a, b, hb, h⟩
    by_cases hz : z = 0
    · exact ⟨0, 1, by simp, by simp [hz]⟩
    · have ha : w021680 c x a ≠ 0 := by rw [← h]; exact mul_ne_zero hb hz
      refine ⟨b, a, ha, ?_⟩
      rw [← h]
      field_simp

theorem w103372 {z : K} :
    z ∈ w900320 c x ↔ ∃ a b, w021680 c x b ≠ 0 ∧ w021680 c x b * z = w021680 c x a :=
  Iff.rfl

theorem w400286 {z : K} (hz : z ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) :
    ∃ a b, w021680 c x b ≠ 0 ∧ w021680 c x b * z = w021680 c x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) ≤ w900320 c x := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (w103372 c x).2 ⟨MvPolynomial.X i, 1, by simp, by simp [w021680]⟩
  exact (w103372 c x).1 (hle hz)

theorem w403269 (b : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x b ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) := by
  induction b using MvPolynomial.induction_on with
  | C n => simp [w021680]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    have hi : w021680 c x (MvPolynomial.X i) = Sum.elim c x i := by simp [w021680]
    exact mul_mem hp (hi ▸ IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))

theorem w153739 (p : Polynomial K)
    (hp : ∀ k, ∃ a b, w021680 c x b ≠ 0 ∧ w021680 c x b * p.coeff k = w021680 c x a) :
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), w021680 c x q ≠ 0 ∧
      a.map (w021680 c x) = Polynomial.C (w021680 c x q) * p := by
  have key : ∀ s : Finset ℕ, ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      w021680 c x q ≠ 0 ∧
        a.map (w021680 c x) = Polynomial.C (w021680 c x q) * ∑ i ∈ s, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, by simp, by simp⟩
    | insert j s hj ih =>
      obtain ⟨q, a, hq, ha⟩ := ih
      obtain ⟨w934057, w723868, hbj, hj'⟩ := hp j
      refine ⟨q * w723868, Polynomial.C w723868 * a + Polynomial.C (q * w934057) * Polynomial.X ^ j,
        by rw [map_mul]; exact mul_ne_zero hq hbj, ?_⟩
      rw [Finset.sum_insert hj]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ha,
        map_mul]
      rw [← hj']
      simp only [map_mul]
      ring
  obtain ⟨q, a, hq, ha⟩ := key p.support
  exact ⟨q, a, hq, by rw [ha, ← p.as_sum_support_C_mul_X_pow]⟩

omit [CharZero K] in
theorem w419437 (t : K) (b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c x t b = (b.map (w021680 c x)).eval t := by
  unfold w930919
  rw [Polynomial.eval_map]

theorem w675354 : w652816 := by
  intro K _ _ γ ι c x hfin
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) with hL
  have := hfin
  have w107972 : ∀ z : L, ∃ a b, w021680 c x b ≠ 0 ∧ w021680 c x b * (z : K) = w021680 c x a :=
    fun z => w400286 c x z.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L K
  have w372585 : IsIntegral L α := IsIntegral.of_finite L α
  have w295639 : (minpoly L α).Monic := minpoly.monic w372585
  set w217705 := (minpoly L α).map (algebraMap L K) with w895501
  have w633312 : w217705.Monic := w295639.map _
  obtain ⟨q, a, hq, ha⟩ := w153739 c x w217705 (fun k => by rw [w895501, Polynomial.coeff_map]; exact w107972 _)
  set d := w021680 c x q with hd
  set θ := d * α with hθ
  have hlift : w217705.scaleRoots d ∈ Polynomial.lifts (w021680 c x) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_or_ge i w217705.natDegree with hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, w217705.natDegree - i = j + 1 := ⟨w217705.natDegree - i - 1, by omega⟩
      refine ⟨a.coeff i * q ^ j, ?_⟩
      rw [hj, map_mul, map_pow, ← Polynomial.coeff_map, ha, Polynomial.coeff_C_mul, pow_succ, ← hd]
      ring
    · rcases hi.eq_or_lt with hi | hi
      · refine ⟨1, ?_⟩
        rw [← hi, Nat.sub_self, pow_zero, mul_one, w633312.coeff_natDegree, map_one]
      · refine ⟨0, ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul, map_zero]
  have w342265 : (w217705.scaleRoots d).Monic := (Polynomial.monic_scaleRoots_iff d).2 w633312
  obtain ⟨W, w408005, w000035, w333099⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift w342265
  have w627810 : W.Monic := w333099
  have w432456 : w930919 c x θ W = 0 := by
    rw [w419437, w408005]
    have h := Polynomial.scaleRoots_eval₂_mul (p := w217705) (RingHom.id K) α d
    simp only [RingHom.id_apply] at h
    change Polynomial.eval (d * α) (w217705.scaleRoots d) = 0
    rw [show Polynomial.eval (d * α) (w217705.scaleRoots d) = Polynomial.eval₂ (RingHom.id K) (d * α) (w217705.scaleRoots d)
      from rfl, h]
    rw [show Polynomial.eval₂ (RingHom.id K) α w217705 = w217705.eval α from rfl, w895501, Polynomial.eval_map,
      ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  have w718289 : d⁻¹ ∈ L := inv_mem (w403269 c x q)
  have w606699 : IntermediateField.adjoin L {θ} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have w579870 : d ≠ 0 := hq
    have w267108 : α = algebraMap L K ⟨d⁻¹, w718289⟩ * θ := by
      change α = d⁻¹ * (d * α)
      field_simp
    rw [w267108]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self L θ)
  have w188311 : IsIntegral L θ := IsIntegral.of_finite L θ
  have w795580 : (minpoly L θ).natDegree = (minpoly L α).natDegree := by
    rw [← IntermediateField.adjoin.finrank w188311, ← IntermediateField.adjoin.finrank w372585, w606699, hα]
  have w552961 : W.degree = (minpoly L θ).degree := by
    rw [w000035, Polynomial.degree_scaleRoots, w895501, Polynomial.degree_map,
      Polynomial.degree_eq_natDegree (minpoly.ne_zero w372585), Polynomial.degree_eq_natDegree (minpoly.ne_zero w188311),
      w795580]
  have w159613 : v896987 c x θ W := by
    intro b hb w580621 k
    have hbl : b.map (w021680 c x) ∈ Polynomial.lifts (algebraMap L K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, w403269 c x _⟩, rfl⟩
    obtain ⟨bL, hbL⟩ := (Polynomial.mem_lifts _).1 hbl
    rw [← Polynomial.coeff_map, ← hbL]
    by_cases h0 : bL = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have w118161 : Polynomial.aeval θ bL = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hbL, ← w419437, w580621]
      have hle := minpoly.degree_le_of_ne_zero L θ h0 w118161
      have h1 : bL.degree ≤ b.degree := by
        rw [← Polynomial.degree_map bL (algebraMap L K), hbL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle.trans_lt (h1.trans_lt (hb.trans_eq w552961)))
  refine ⟨θ, W, w627810, w432456, ?_, w159613, ?_⟩
  ·
    intro w197245
    have hN : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        have h1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero w627810 h
        rw [h1, w419437, Polynomial.map_one, Polynomial.eval_one] at w432456
        exact one_ne_zero w432456
      · exact h
    have hlt : (Polynomial.derivative W).degree < W.degree := Polynomial.degree_derivative_lt w627810.ne_zero
    have h := w159613 _ hlt w197245 (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hN, w627810.coeff_natDegree] at h
    rw [map_mul, map_one, one_mul, map_add, map_natCast, map_one] at h
    have w713276 : ((W.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (W.natDegree - 1)
    exact w713276 h
  ·
    intro y
    have hy : y ∈ IntermediateField.adjoin L {θ} := by rw [w606699]; exact IntermediateField.mem_top
    have hy' : y ∈ Algebra.adjoin L {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w188311.isAlgebraic]
      exact hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hy'
    obtain ⟨q', a', hq', ha'⟩ := w153739 c x (p.map (algebraMap L K))
      (fun k => by rw [Polynomial.coeff_map]; exact w107972 _)
    refine ⟨q', a', hq', ?_⟩
    rw [w419437, ha', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Polynomial.aeval_def]

end w439130.V.w972680
