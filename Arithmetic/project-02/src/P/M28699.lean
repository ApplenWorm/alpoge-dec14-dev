import P.M08416

noncomputable section
namespace w439130.Flat.w830469
open MvPolynomial NumberField w439130.v896959

variable {F : Type} [Field F] [NumberField F]

theorem w137723 {ι : Type} (w : ι → ℕ) (z : ι → 𝓞 F) (c : F) (i D : ℕ) {P : MvPolynomial ι ℤ}
    (hP : P.IsWeightedHomogeneous w D) :
    aeval (fun l => (z l : F) / c ^ (w l * i)) P = ((aeval z P : 𝓞 F) : F) / c ^ (D * i) := by
  have hc : ((aeval z P : 𝓞 F) : F) = aeval (fun l => (z l : F)) P := by
    have h := MvPolynomial.aeval_algebraMap_apply (R := ℤ) (B := F) z P
    simpa [Function.comp_def] using h.symm
  have w990265 : (fun l => (z l : F) / c ^ (w l * i)) = fun l => ((c ^ i)⁻¹) ^ w l * (z l : F) := by
    funext l
    rw [div_eq_inv_mul, inv_pow, ← pow_mul, mul_comm i]
  rw [hc, w990265]
  have key : aeval (fun l => ((c ^ i)⁻¹) ^ w l * (z l : F)) P = ((c ^ i)⁻¹) ^ D * aeval (fun l => (z l : F)) P := by
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hw : Finsupp.weight w d = D := hP (mem_support_iff.mp hd)
    rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
    simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      Finsupp.sum, smul_eq_mul]
    simp only [mul_comm (w _) (d _)]
    ring
  rw [key, inv_pow, ← pow_mul, div_eq_inv_mul, mul_comm i D]

theorem w779849 (x : 𝓞 F) : 0 ≤ w168457 x :=
  Real.log_nonneg (le_max_left _ _)

theorem w763970 (x : 𝓞 F) : house (x : F) ≤ Real.exp (w168457 x) := by
  unfold w168457
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem w357141 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : w168457 x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem w137327 (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ Real.exp (w168457 x + w168457 y) := by
    rw [Real.exp_add]
    push_cast
    exact (house_mul_le _ _).trans (mul_le_mul (w763970 x) (w763970 y) (house_nonneg _)
      (Real.exp_pos _).le)
  have h1 : (1 : ℝ) ≤ Real.exp (w168457 x + w168457 y) := Real.one_le_exp (add_nonneg (w779849 x) (w779849 y))
  simpa using w357141 h1 h

theorem w881864 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem w174658 {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem w915451 {U x : 𝓞 F} {Y : ℝ} (hU : ∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) (w416294 : U ≠ 0)
    (hY : 0 ≤ Y) (h : w168457 (x * U) ≤ Y + w168457 U) : w168457 x ≤ Y + Real.log 3 := by
  have w770191 : (U : F) ≠ 0 := by simpa using w416294
  have h1 : 1 ≤ house (U : F) := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe U) w770191
  have w817497 : w168457 U = Real.log (house (U : F)) := by unfold w168457; rw [max_eq_right h1]
  have hxU : house ((x * U : 𝓞 F) : F) ≤ Real.exp Y * house (U : F) := by
    refine (w763970 _).trans ?_
    calc Real.exp (w168457 (x * U)) ≤ Real.exp (Y + w168457 U) := Real.exp_le_exp.mpr h
      _ = Real.exp Y * house (U : F) := by
        rw [Real.exp_add, w817497, Real.exp_log (zero_lt_one.trans_le h1)]
  have w573381 : ∀ v : InfinitePlace F, v (x : F) ≤ 3 * Real.exp Y := by
    intro v
    have hvU : 0 < v (U : F) := (AbsoluteValue.pos_iff _).mpr w770191
    have hm : v (x : F) * v (U : F) ≤ 3 * Real.exp Y * v (U : F) := by
      calc v (x : F) * v (U : F) = v ((x * U : 𝓞 F) : F) := by push_cast; rw [map_mul]
        _ ≤ house ((x * U : 𝓞 F) : F) := w881864 v _
        _ ≤ Real.exp Y * house (U : F) := hxU
        _ ≤ Real.exp Y * (3 * v (U : F)) := mul_le_mul_of_nonneg_left (hU v) (Real.exp_pos _).le
        _ = 3 * Real.exp Y * v (U : F) := by ring
    exact le_of_mul_le_mul_right hm hvU
  have h3 : (1 : ℝ) ≤ 3 * Real.exp Y := by
    have := Real.one_le_exp hY
    linarith
  calc w168457 x ≤ Real.log (3 * Real.exp Y) := w357141 h3 (w174658 w573381)
    _ = Y + Real.log 3 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, add_comm]

theorem w255018 {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : w168457 x ≤ b) (hy : w168457 y ≤ b) :
    w168457 (x - y) ≤ Real.log 2 + b := by
  have h : house ((x - y : 𝓞 F) : F) ≤ 2 * Real.exp b := by
    have hs : house ((x - y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
      push_cast
      unfold house
      rw [map_sub]
      exact norm_sub_le _ _
    have h1 := (w763970 x).trans (Real.exp_le_exp.mpr hx)
    have h2 := (w763970 y).trans (Real.exp_le_exp.mpr hy)
    linarith
  have h1 : (1 : ℝ) ≤ 2 * Real.exp b := by have := Real.one_le_exp hb; linarith
  calc w168457 (x - y) ≤ Real.log (2 * Real.exp b) := w357141 h1 h
    _ = Real.log 2 + b := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

theorem w119883 {α : Type} (s : Finset α) (x : α → 𝓞 F) {b : ℝ} (hb : 0 ≤ b) (h : ∀ a ∈ s, w168457 (x a) ≤ b) :
    w168457 (∑ a ∈ s, x a) ≤ Real.log (s.card + 1) + b := by
  have hs : house ((∑ a ∈ s, x a : 𝓞 F) : F) ≤ (s.card + 1) * Real.exp b := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ a ∈ s, house (x a : F) ≤ ∑ _a ∈ s, Real.exp b :=
          Finset.sum_le_sum fun a ha => (w763970 _).trans (Real.exp_le_exp.mpr (h a ha))
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s.card + 1) * Real.exp b := by nlinarith [Real.exp_pos b]
  have h1 : (1 : ℝ) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    have : (1 : ℝ) ≤ s.card + 1 := by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]
    nlinarith
  calc w168457 (∑ a ∈ s, x a) ≤ Real.log ((s.card + 1) * Real.exp b) := w357141 h1 hs
    _ = Real.log (s.card + 1) + b := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

theorem w787826 {Q : F} (a b : F) {x y T : ℕ} (h : x + y = T) :
    a / Q ^ x * (b / Q ^ y) = a * b / Q ^ T := by
  rw [div_mul_div_comm, ← pow_add, h]

end w439130.Flat.w830469
