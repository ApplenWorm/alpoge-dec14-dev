import P.M20549

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module w439130.D

variable {K : Type} [Field K] [NumberField K]

private lemma w412762 (c : K) :
    Real.log (max 1 (house c)) ≤ Height.logHeight₁ c := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ c‖₊)
  have w115161 : house c = InfinitePlace.mk φ c := by
    rw [house_eq_sup', hφ, InfinitePlace.apply, coe_nnnorm]
  set w := InfinitePlace.mk φ
  have hw : 0 ≤ w c := by rw [w115161.symm]; exact house_nonneg c
  rw [w115161, ← Real.posLog_eq_log_max_one hw, NumberField.logHeight₁_eq]
  have h₁ : Real.posLog (w c) ≤ w.mult * Real.posLog (w c) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h₂ : (w.mult : ℝ) * Real.posLog (w c) ≤ ∑ v : InfinitePlace K, v.mult * Real.posLog (v c) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * Real.posLog (v c))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h₃ : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v c) := finsum_nonneg fun _ ↦ Real.posLog_nonneg
  linarith

private lemma w035952 (c : K) :
    Height.logHeight₁ c = finrank ℚ K * w351061.ht c := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  rw [w351061.ht, mul_div_cancel₀ _ hd.ne']

private lemma w797177 {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ w097175 ∈ G.support, w097175 0 ≤ δ ∧ w097175 1 ≤ δ := by
    intro w097175 hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun w097175 ↦ (w097175 0, w097175 1)) ?_ ?_
        · intro w097175 hmo
          have := hle w097175 hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem w768373 (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ)
    (hδ : G.totalDegree ≤ δ)
    (hH : ∀ m, w351061.ht (G.coeff m) ≤ H) :
    ∃ (m : ℕ) (G₀ : MvPolynomial (Fin 2) (𝓞 K)), 0 < m ∧ G₀.map (algebraMap (𝓞 K) K) = (m : K) • G ∧
      Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H ∧
      ∀ w097175, Real.log (max 1 (house ((G₀.coeff w097175 : 𝓞 K) : K))) ≤
          2 * finrank ℚ K * (δ + 1) ^ 2 * (H + 1) := by
  choose n w143865 hnle w603886 using fun c : K ↦ NumberField.exists_nat_le_mulHeight₁ c
  have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have w152520 : 0 ≤ H := (div_nonneg (Height.zero_le_logHeight₁ _) hd).trans (hH 0)
  have w700731 : ∀ w097175, Height.logHeight₁ (G.coeff w097175) ≤ finrank ℚ K * H := fun w097175 ↦ by
    rw [w035952]; exact mul_le_mul_of_nonneg_left (hH w097175) hd
  have w555781 : ∀ c : K, Real.log (n c) ≤ Height.logHeight₁ c := fun c ↦
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (w143865 c))) (hnle c)
  set m := ∏ w097175 ∈ G.support, n (G.coeff w097175) with hm
  have hm0 : 0 < m := Finset.prod_pos fun w097175 _ ↦ Nat.pos_of_ne_zero (w143865 _)
  have hint : ∀ w097175, IsIntegral ℤ ((m : K) * G.coeff w097175) := by
    intro w097175
    by_cases hmo : w097175 ∈ G.support
    · rw [hm, ← Finset.mul_prod_erase _ _ hmo, Nat.cast_mul, mul_comm ((n (G.coeff w097175) : ℕ) : K),
          mul_assoc]
      exact (isIntegral_natCast _).mul (w603886 _)
    · rw [MvPolynomial.notMem_support_iff.mp hmo, mul_zero]; exact isIntegral_zero
  let a : (Fin 2 →₀ ℕ) → 𝓞 K := fun w097175 ↦ ⟨(m : K) * G.coeff w097175, hint w097175⟩
  have ha : ∀ w097175, ((a w097175 : 𝓞 K) : K) = m * G.coeff w097175 := fun _ ↦ rfl
  clear_value a
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ w097175 ∈ G.support, MvPolynomial.monomial w097175 (a w097175)
  have hG₀ : ∀ w097175, ((G₀.coeff w097175 : 𝓞 K) : K) = m * G.coeff w097175 := by
    intro w097175
    rw [MvPolynomial.coeff_sum]
    by_cases hmo : w097175 ∈ G.support
    · rw [Finset.sum_eq_single_of_mem w097175 hmo fun b _ hb ↦ by simp [MvPolynomial.coeff_monomial, hb]]
      simp [MvPolynomial.coeff_monomial, ha]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
          simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem hb hmo],
        MvPolynomial.notMem_support_iff.mp hmo, mul_zero]
      rfl
  have w418460 : Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H :=
    calc Real.log m = ∑ w097175 ∈ G.support, Real.log (n (G.coeff w097175)) := by
          rw [hm, Nat.cast_prod, Real.log_prod]
          exact fun w097175 _ ↦ Nat.cast_ne_zero.mpr (w143865 _)
      _ ≤ ∑ w992438 ∈ G.support, finrank ℚ K * H :=
          Finset.sum_le_sum fun w097175 _ ↦ (w555781 _).trans (w700731 w097175)
      _ = G.support.card * (finrank ℚ K * H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((δ + 1) ^ 2 : ℕ) * (finrank ℚ K * H) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (w797177 G hδ)) (mul_nonneg hd w152520)
      _ = finrank ℚ K * (δ + 1) ^ 2 * H := by push_cast; ring
  refine ⟨m, G₀, hm0, ?_, w418460, fun w097175 ↦ ?_⟩
  · ext w097175
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    exact hG₀ w097175
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    have hh := house_nonneg (G.coeff w097175)
    have hmax : max 1 ((m : ℝ) * house (G.coeff w097175)) ≤ m * max 1 (house (G.coeff w097175)) :=
      max_le (by nlinarith [le_max_left 1 (house (G.coeff w097175))])
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have w463900 : Real.log (max 1 ((m : ℝ) * house (G.coeff w097175))) ≤
        Real.log m + Real.log (max 1 (house (G.coeff w097175))) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by positivity) hmax
    have hc := (w412762 (G.coeff w097175)).trans (w700731 w097175)
    have hδ1 : (1 : ℝ) ≤ (δ + 1) ^ 2 := one_le_pow₀
        (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)])
    have w702439 : finrank ℚ K * H ≤ finrank ℚ K * (δ + 1) ^ 2 * H := by
      nlinarith [mul_nonneg hd w152520]
    rw [hG₀, house_nat_mul]
    nlinarith [mul_nonneg (mul_nonneg hd (by positivity : (0 : ℝ) ≤ (δ + 1) ^ 2)) zero_le_one]

end w403962.w578840
