import Mathlib
set_option autoImplicit false

namespace w341306.w916073
open MvPolynomial NumberField IsDedekindDomain
theorem v840495 {σ k F : Type} [Fintype σ] [Field k] [Field F] [Algebra k F] {E : MvPolynomial σ k} {D : ℕ} (h : E.IsHomogeneous D) (z : σ → F) (c : F) :
    aeval (fun i => z i / c) E = aeval z E / c ^ D := by
  simp only [aeval_def, eval₂_eq', div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun α m => ?_
  rw [← Finsupp.degree_eq_sum, by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n), mul_div_assoc]
theorem w475112 {σ k : Type} [Field k] (o : σ) (ψ : MvPolynomial σ k) {D : ℕ} (l : ψ.totalDegree ≤ D) : ∃ E : MvPolynomial σ k, E.IsHomogeneous D ∧
    ∀ (F : Type) [Field F] [Algebra k F] (z : σ → F), z o = 1 → aeval z E = aeval z ψ := by
  refine ⟨∑ m ∈ Finset.range (D + 1), X o ^ (D - m) * homogeneousComponent m ψ, .sum _ _ _ fun m q => ?_, fun F _ _ z h => ?_⟩
  · have := (isHomogeneous_X_pow o (D - m)).mul (homogeneousComponent_isHomogeneous m ψ)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 q))] at this
  · conv_rhs => rw [← ψ.sum_homogeneousComponent, Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ l)) fun m _ q =>
      homogeneousComponent_eq_zero m ψ (not_lt.1 (mt Finset.mem_range.2 q))]
    simp only [map_sum, map_mul, map_pow, aeval_X, h, one_pow, one_mul]
theorem v319415 {K ι : Type} [Field K] [CharZero K] [Finite ι] {s : ℕ} (x : ι → K) (ψ : Fin s → MvPolynomial ι ℚ) : ∃ (M D : ℕ) (π : Fin (M + 1) → MvPolynomial ι ℚ)
    (E : Fin s → MvPolynomial (Fin (M + 1)) ℚ), π 0 = 1 ∧ (∀ b, aeval x (π b) ≠ 0 ∧ (π b = 1 ∨ ∃ i, π b = X i)) ∧ (∀ i, x i = 0 ∨ ∃ b, aeval x (π b) = x i) ∧ (∀ l, (E l).IsHomogeneous D) ∧
      ∀ (F : Type) [Field F] [CharZero F] (y : ι → F), (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → ∀ l, aeval (fun b => aeval y (π b)) (X 0 * E l) = aeval y (ψ l) := by
  classical
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin {i // x i ≠ 0}
  let ρ : ι → MvPolynomial (Fin (M + 1)) ℚ := fun i => if h : x i = 0 then 0 else X (e ⟨i, h⟩).succ
  choose E h1 h2 using fun l => w475112 0 (bind₁ ρ (ψ l)) (Finset.le_sup (f := fun l => (bind₁ ρ (ψ l)).totalDegree) (Finset.mem_univ l))
  refine ⟨M, _, Fin.cons 1 fun a => X (e.symm a), E, rfl, Fin.cases ⟨by simp, .inl rfl⟩ fun a => ⟨(aeval_X x _).trans_ne (e.symm a).2, .inr ⟨_, rfl⟩⟩,
    fun i => or_iff_not_imp_left.2 fun h => ⟨(e ⟨i, h⟩).succ, by simp⟩, h1, fun F _ _ y k l => ?_⟩
  rw [map_mul, aeval_X, h2 l F _ (by simp), aeval_bind₁, Fin.cons_zero, map_one, one_mul]
  refine congrArg (aeval · (ψ l)) (_root_.funext fun i => ?_)
  by_cases h : x i = 0
  · simpa [ρ, h] using (k (X i) ((aeval_X x i).trans h)).symm
  · simp [ρ, h]
section
variable {F : Type} [Field F] {M D s : ℕ} (z : Fin (M + 1) → F)
theorem val [CharZero F] (O : ValuationSubring F) (w628036 : ∀ a : ℚ, algebraMap ℚ F a ∈ O) (z0 : z 0 = 1) (E : Fin s → MvPolynomial (Fin (M + 1)) ℚ) (h : ∀ l, (E l).IsHomogeneous D) (l₀ : Fin s) :
    ((∀ b, z b ∈ O) ∧ ∃ l, O.valuation (aeval z (X 0 * E l)) = 1) ∨ ∃ b l, (∀ i, z i / z b ∈ O) ∧ O.valuation (aeval z (X 0 * E l) / z b ^ (1 + D)) < 1 ∧
      ∀ l', O.valuation (aeval z (X 0 * E l')) ≤ O.valuation (aeval z (X 0 * E l)) := by
  have : Nonempty (Fin s) := ⟨l₀⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (z b)
  obtain ⟨l, hl⟩ := Finite.exists_max fun l => O.valuation (aeval z (X 0 * E l))
  have m : ∀ i, z i / z b ∈ O := fun i => O.mem_of_valuation_le_one _ (by rw [map_div₀]; exact div_le_one_of_le₀ (hb i) zero_le)
  have e : O.valuation (aeval (fun i => z i / z b) (E l)) ≤ 1 := (O.valuation_le_one_iff _).2 (eval₂_mem (fun _ _ => w628036 _) m)
  refine or_iff_not_imp_right.2 fun c => ?_
  have u := not_lt.1 fun q => c ⟨b, l, m, q, hl⟩
  have u' := u
  rw [← v840495 ((isHomogeneous_X ℚ 0).mul (h l)), map_mul, map_mul, aeval_X] at u'
  have w : O.valuation (z b) = 1 := by
    have := le_antisymm ((O.valuation_le_one_iff _).2 (m 0)) (u'.trans (mul_le_of_le_one_right' e))
    rwa [z0, one_div, map_inv₀, inv_eq_one] at this
  have i : ∀ i, z i ∈ O := fun i => O.mem_of_valuation_le_one _ ((hb i).trans_eq w)
  rw [map_div₀, map_pow, w, one_pow, div_one] at u
  exact ⟨i, l, le_antisymm ((O.valuation_le_one_iff _).2 (eval₂_mem (fun _ _ => w628036 _) i)) u⟩
theorem w710273 (O : ValuationSubring F) {a c : F} (h : O.valuation a = 1) (m : c ∈ O) (n : c ≠ 0) (D : ℕ) : 1 ≤ O.valuation (a / c ^ D) := by
  rw [map_div₀, h, map_pow, one_div]
  exact (one_le_inv₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 n)) D)).2 (pow_le_one' ((O.valuation_le_one_iff c).2 m) D)
variable [NumberField F]
theorem w389279 (w : FinitePlace F) {a : F} (h : a ∈ (w.maximalIdeal.valuation F).valuationSubring) : w a ≤ 1 := by
  obtain ⟨n, d, e⟩ := w.maximalIdeal.exists_primeCompl_mul_eq_of_integer a h
  have u := congrArg w e
  rw [map_mul, ← w.norm_embedding_eq (algebraMap _ F d.1), (FinitePlace.norm_eq_one_iff_notMem F w.maximalIdeal d.1).2 d.2, mul_one] at u
  exact u.trans_le ((w.norm_embedding_eq _).symm.trans_le (FinitePlace.norm_le_one F w.maximalIdeal n))
theorem w757149 (z0 : z 0 = 1) (a : Fin s → F) {N : ℕ} (h : ∀ O : ValuationSubring F, O.valuation (N : F) = 1 → (∀ b, z b ∈ O) ∧ ∃ l, O.valuation (a l) = 1) (w : FinitePlace F)
    (k : (⨆ l, w (a l)) / (⨆ b, w (z b)) ^ D < 1) : (N : 𝓞 F) ∈ w.maximalIdeal.asIdeal := by
  by_contra n
  obtain ⟨m, l, e⟩ := h (w.maximalIdeal.valuation F).valuationSubring ((w.maximalIdeal.valuation F).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.1
    (map_natCast (algebraMap (𝓞 F) F) N ▸ w.maximalIdeal.valuation_eq_one_iff_notMem.2 n))
  have u := w389279 w (a := (a l)⁻¹) (ValuationSubring.mem_of_valuation_le_one _ _ (by rw [map_inv₀, e, inv_one]))
  rw [map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 fun q => by simp [q] at e)] at u
  rw [show ⨆ b, w (z b) = 1 from le_antisymm (ciSup_le fun b => w389279 w (m b)) ((z0 ▸ map_one w : w (z 0) = 1).ge.trans
    (le_ciSup (f := fun b => w (z b)) (Set.finite_range _).bddAbove 0)), one_pow, div_one] at k
  exact k.not_ge (u.trans (le_ciSup (f := fun l => w (a l)) (Set.finite_range _).bddAbove l))
theorem w361913 {N : ℕ} (w314287 : 0 < N) (S : Set (FinitePlace F)) (h : ∀ w ∈ S, (N : 𝓞 F) ∈ w.maximalIdeal.asIdeal) :
    ∑ᶠ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Module.finrank ℚ F * Real.log N := by
  replace h : ∀ w ∈ S, w.maximalIdeal.asIdeal ∣ Ideal.span {(N : 𝓞 F)} := fun w q => Ideal.dvd_span_singleton.2 (h w q)
  have n0 : Ideal.span {(N : 𝓞 F)} ≠ 0 := fun z => Nat.cast_ne_zero.2 w314287.ne' (Ideal.span_singleton_eq_bot.1 z)
  have f : S.Finite := ((Ideal.finite_factors n0).preimage (f := fun w : FinitePlace F => w.maximalIdeal) FinitePlace.maximalIdeal_injective.injOn).subset fun w q => h w q
  have d0 : ∏ w ∈ f.toFinset, w.maximalIdeal.asIdeal ∣ Ideal.span {(N : 𝓞 F)} := Finset.prod_dvd_of_coprime
    (fun w _ w' _ n => HeightOneSpectrum.isCoprime_of_ne w.maximalIdeal w'.maximalIdeal fun e => n (FinitePlace.maximalIdeal_injective e)) fun w q => h w (f.mem_toFinset.1 q)
  have d := map_dvd (Ideal.absNorm : Ideal (𝓞 F) →*₀ ℕ) d0
  have p : ∀ w : FinitePlace F, (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := fun w => Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.maximalIdeal.ne_bot))
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at d
  rw [finsum_mem_eq_finite_toFinset_sum _ f, ← Real.log_prod fun w _ => (p w).ne', ← Real.log_pow]
  exact Real.log_le_log (Finset.prod_pos fun w _ => p w) (by exact_mod_cast Nat.le_of_dvd (pow_pos w314287 _) d)
end
end w341306.w916073
