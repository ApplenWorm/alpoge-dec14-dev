import P.M91737

noncomputable section
namespace w439130.w660845
open NumberField Polynomial IntermediateField Module
open w845435 (w340002)

namespace w361477
variable {F : Type} [Field F] [NumberField F]

theorem w080101 (x y : F) : w351061.ht (x + y) ≤ 1 + w351061.ht x + w351061.ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank F] at h
  have h2 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F :=
    mul_le_of_le_one_right hd.le (by linarith [Real.log_two_lt_d9])
  unfold w351061.ht
  rw [add_assoc, ← add_div, add_div' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

theorem w748277 (x y : F) : w351061.ht (x * y) ≤ w351061.ht x + w351061.ht y := by
  unfold w351061.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem w229109 (e : ℕ) : w351061.ht (e : F) ≤ Real.log e := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range e) fun _ => 1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero, totalWeight_eq_finrank F] at h
  unfold w351061.ht
  rw [div_le_iff₀ hd, mul_comm]
  exact h

theorem w385536 {n : ℤ} (hn : n ≠ 0) : w351061.ht (n : F) ≤ Real.log (max 1 (house (n : ℚ))) := by
  have h : w351061.ht (n : F) = w351061.ht (n.natAbs : F) := by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      unfold w351061.ht
      rw [Height.logHeight₁_neg]
  rw [h, house_intCast]
  refine (w229109 _).trans (Real.log_le_log (by exact_mod_cast Int.natAbs_pos.2 hn) (le_max_of_le_right ?_))
  rw [Nat.cast_natAbs]

theorem w252265 {X Y : ℝ} (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    2 * (X ^ 20 * Y) + 2 * X ^ 3 + X + 2 + 3 * (X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1)) ≤ X ^ 200 * Y := by
  have h1 : 1 ≤ X := by linarith
  have w857491 : ∀ i : ℕ, i ≤ 190 → X ^ i ≤ X ^ 190 * Y := fun i hi =>
    (pow_le_pow_right₀ h1 hi).trans (le_mul_of_one_le_right (by positivity) hY)
  have a : X ^ 20 * Y ≤ X ^ 190 * Y := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) (by linarith)
  have b : 2 ^ 10 * (X ^ 190 * Y) ≤ X ^ 10 * (X ^ 190 * Y) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hX 10) (by positivity)
  have c : X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1) = X ^ 190 * Y + X ^ 170 + X ^ 150 := by ring
  have d : X ^ 200 * Y = X ^ 10 * (X ^ 190 * Y) := by ring
  have e := w857491 1 (by norm_num)
  rw [pow_one] at e
  rw [c, d]
  linarith [w857491 3 (by norm_num), w857491 170 (by norm_num), w857491 150 (by norm_num)]

end w361477

open w361477 in
theorem w506570 : w361477 := by
  intro hS hF hP δ H f Ω _ _ x y hf hgen hg
  obtain ⟨M, C₀, κ, a₀, hκ, ha₀, w240261, ht, hM, w446516, -⟩ := hS δ ℚ (algebraMap ℚ w340002)
    (MvPolynomial.map (Int.castRingHom ℚ) f) H Ω x y
    ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hf.1)
    (fun m => by
      rw [MvPolynomial.coeff_map]
      exact ((w209181.w517957 _ H).2 (hf.2 m)).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])))
    (by rwa [MvPolynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom w340002)])
  obtain ⟨M', C₁, b, hb, ht', hM', w947021⟩ := hF δ _ M Ω C₀ _ hM w446516
  obtain ⟨E, _, _, i, A, B, Q, u, hu, hQ, w077823, e₁, e₂⟩ := hP δ _ M' Ω C₁ _ hM' w947021 hg
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (a₀ : ℚ) = n := ⟨Rat.ringOfIntegersEquiv a₀, (Rat.ringOfIntegersEquiv_apply_coe a₀).symm⟩
  have w143865 : n ≠ 0 := fun h => ha₀ (RingOfIntegers.coe_eq_zero_iff.1 (hn.trans (by rw [h, Int.cast_zero])))
  simp only [finrank_self, Nat.cast_one, mul_one] at w240261 w077823
  rw [hn] at w240261 e₂
  rw [map_intCast, map_intCast] at e₂
  have w055743 : C₀.t - b ≠ 0 := fun h => C₀.transcendental (by
    rw [sub_eq_zero.1 h]; exact isAlgebraic_natCast b)
  have e₀ : (x - κ * y - b) * C₁.t = 1 := by rw [ht', ← ht]; exact mul_inv_cancel₀ w055743
  have w671926 : A ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero, map_zero, mul_eq_zero, ht', inv_eq_zero] at e₁
    have alg : IsAlgebraic w340002 u := ⟨Q.map i, (Polynomial.map_ne_zero_iff i.injective).2 hQ, e₁.resolve_left w055743⟩
    have := isAlgebraic_adjoin_simple alg.isIntegral
    exact hgen.2.1 (IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (R := w340002) (⟨x, hu ▸ mem_top⟩ : w340002⟮u⟯)))
  generalize hX : (δ : ℝ) + 2 = Z at w240261 w077823 ⊢
  generalize hY : (H : ℝ) + 1 = Y at w240261 w077823 ⊢
  obtain ⟨dA, w975141⟩ := w077823 A (by simp)
  obtain ⟨w187344, w131807⟩ := w077823 B (by simp)
  obtain ⟨w926911, sQ⟩ := w077823 Q (by simp)
  have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hZ2 : 2 ≤ Z := by linarith
  have w722820 : 1 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have num := w252265 hZ2 w722820
  have w669737 := (w385536 (F := E) w143865).trans w240261
  have w582664 : w351061.ht (b : E) ≤ 2 * Z ^ 3 := by
    have h₁ : (b : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast hb
    have h₂ : (δ : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ hδ (by linarith) 3
    linarith [w229109 (F := E) b, Real.log_le_self (Nat.cast_nonneg (α := ℝ) b)]
  have w155007 : w351061.ht (κ : E) ≤ Z := by
    have h₁ : (κ : ℝ) ≤ δ := by exact_mod_cast hκ
    linarith [w229109 (F := E) κ, Real.log_le_self (Nat.cast_nonneg (α := ℝ) κ)]
  have p₁ : (0 : ℝ) ≤ Z ^ 20 * Y := by positivity
  have p₂ : (0 : ℝ) ≤ Z ^ 3 := by positivity
  have p₃ : (0 : ℝ) ≤ Z ^ 150 * (Z ^ 20 * (Z ^ 20 * Y + 1) + 1) := by
    positivity
  refine ⟨E, inferInstance, inferInstance, i, C ((n : E) * b) * A + C (n : E) * Q + C (κ : E) * B, B, C (n : E) * A, u,
    hu, mul_ne_zero (C_ne_zero.2 (Int.cast_ne_zero.2 w143865)) w671926, fun P hP => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · refine ⟨natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans dA)
        ((natDegree_C_mul_le _ _).trans w926911)) ((natDegree_C_mul_le _ _).trans w187344), fun k => ?_⟩
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
      linarith [w080101 ((n : E) * b * A.coeff k + n * Q.coeff k) (κ * B.coeff k),
        w080101 ((n : E) * b * A.coeff k) (n * Q.coeff k), w748277 ((n : E) * b) (A.coeff k),
        w748277 (n : E) b, w748277 (n : E) (Q.coeff k), w748277 (κ : E) (B.coeff k), w975141 k, w131807 k, sQ k]
    · exact ⟨w187344, fun k => by linarith [w131807 k]⟩
    · refine ⟨(natDegree_C_mul_le _ _).trans dA, fun k => ?_⟩
      rw [coeff_C_mul]
      linarith [w748277 (n : E) (A.coeff k), w975141 k]
  · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, aeval_C, map_intCast, map_natCast,
      Polynomial.map_intCast, Polynomial.map_natCast]
    rw [← e₁, ← e₂]
    linear_combination ((n : Ω) * aeval u (Q.map i)) * e₀
  · simp only [Polynomial.map_mul, map_C, map_mul, aeval_C, map_intCast, Polynomial.map_intCast]
    rw [← e₁, ← e₂]
    ring

end w439130.w660845
