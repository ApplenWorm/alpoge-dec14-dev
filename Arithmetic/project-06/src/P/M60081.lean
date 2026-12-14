module
public import P.M61427

@[expose] public section

open w387988 Matrix

namespace w461327.G
noncomputable section

section Val
variable {O : ValuationSubring ℂ} {p : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} {x z z' : ℂ}

theorem w491578 (n : ℤ) : O.valuation (n : ℂ) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O n)

theorem w542592 (d1 : ∀ k, Ψ.degreeOf k ≤ p) (d2 : Ψ.totalDegree < 2 * p) (hx : 1 < O.valuation x) (z : ℂ) :
    O.valuation (p * MvPolynomial.aeval ![x, z] Ψ) <
      O.valuation x ^ p * max (O.valuation z ^ p) (O.valuation x) := by
  set A := O.valuation x
  set B := O.valuation z
  have w160042 : 0 < A := zero_lt_one.trans hx
  have hp : O.valuation (p : ℂ) ≤ 1 := by simp
  rw [map_mul]
  refine (mul_le_of_le_one_left' hp).trans_lt ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine O.valuation.map_sum_lt (mul_pos (pow_pos w160042 _) (lt_max_of_lt_right w160042)).ne' fun m hm ↦ ?_
  have a := MvPolynomial.degreeOf_le_iff.1 (d1 0) m hm
  have b := MvPolynomial.degreeOf_le_iff.1 (d1 1) m hm
  have c := (MvPolynomial.le_totalDegree hm).trans_lt d2
  rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two] at c
  rw [map_mul, Fin.prod_univ_two]
  refine (mul_le_of_le_one_left' (w491578 _)).trans_lt ?_
  simp only [map_mul, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
  change A ^ m 0 * B ^ m 1 < _
  have h1 : A ^ m 0 ≤ A ^ p := pow_le_pow_right₀ hx.le a
  rcases le_or_gt B 1 with hB | hB
  · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1
      (((pow_le_one₀ zero_le hB).trans_lt hx).trans_le (le_max_right _ _)) zero_le (pow_pos w160042 _)
  rcases b.lt_or_eq with b | b
  · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1
      ((pow_lt_pow_right₀ hB b).trans_le (le_max_left _ _)) zero_le (pow_pos w160042 _)
  · rw [b]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (pow_lt_pow_right₀ hx (by omega)) (le_max_left _ _) zero_le
      (lt_max_of_lt_right w160042)

theorem w766869 (d1 : ∀ k, Ψ.degreeOf k ≤ p) (d2 : Ψ.totalDegree < 2 * p) (hx : 1 < O.valuation x)
    (h : (z - x ^ p) * (z ^ p - x) + p * MvPolynomial.aeval ![x, z] Ψ = 0) :
    O.valuation z = O.valuation x ^ p ∨ O.valuation (z ^ p - x) < O.valuation x := by
  by_contra! ⟨h1, h2⟩
  have h3 := w542592 d1 d2 hx z
  rw [← neg_eq_of_add_eq_zero_right h, Valuation.map_neg, map_mul] at h3
  refine h3.not_ge (mul_le_mul' ?_ ?_)
  · rw [sub_eq_add_neg, O.valuation.map_add_of_distinct_val (by simpa using h1)]
    simp
  · by_cases h4 : O.valuation z ^ p = O.valuation x
    · simpa [h4] using h2
    · rw [sub_eq_add_neg, O.valuation.map_add_of_distinct_val (by simpa using h4)]
      simp

theorem small (h : O.valuation (z ^ p - x) < O.valuation x) : O.valuation z ^ p = O.valuation x := by
  simpa using O.valuation.map_eq_of_sub_lt h

theorem w385538 (hp : 1 < p) (hx : 1 < O.valuation x) (h : O.valuation z ^ p = O.valuation x)
    (h' : O.valuation z' = O.valuation x ^ p) : O.valuation (z⁻¹ + z'⁻¹) ^ p * O.valuation x = 1 := by
  have h1 : 1 < O.valuation z := by
    by_contra! h1
    exact (h ▸ pow_le_one₀ zero_le h1 : O.valuation x ≤ 1).not_gt hx
  have h2 : O.valuation z < O.valuation z' := by
    rw [h']
    exact (h ▸ lt_self_pow₀ h1 hp : _ < O.valuation x).trans (lt_self_pow₀ hx hp)
  rw [O.valuation.map_add_eq_of_lt_left
    (by rw [map_inv₀, map_inv₀]; exact inv_strictAnti₀ (zero_lt_one.trans h1) h2), map_inv₀, inv_pow, h,
    inv_mul_cancel₀ (zero_lt_one.trans hx).ne']

theorem w678003 (hp : Odd p) (hx : 1 < O.valuation x) (h2 : O.valuation 2 = 1)
    (h : O.valuation (z ^ p - x) < O.valuation x) (h' : O.valuation (z' ^ p - x) < O.valuation x) :
    O.valuation (z⁻¹ + z'⁻¹) ^ p * O.valuation x = 1 := by
  have w160042 := zero_lt_one.trans hx
  have a := small h
  have b := small h'
  have e : O.valuation z = O.valuation z' := (pow_left_inj₀ zero_le zero_le hp.pos.ne').1 (a.trans b.symm)
  have z0 : z ≠ 0 := by
    rintro rfl
    simp [← a, hp.pos.ne'] at w160042
  have w617143 : z' ≠ 0 := by
    rintro rfl
    simp [← b, hp.pos.ne'] at w160042
  have r : z / z' ∈ O := (O.valuation_le_one_iff _).1 (by simp [e, w617143])
  have c : O.valuation (z / z' + 1) = 1 := by
    refine ((O.valuation_le_one_iff _).2 (add_mem r (one_mem O))).eq_of_not_lt fun c ↦ ?_
    obtain ⟨s, hs⟩ := hp.add_dvd_pow_add_pow (⟨_, r⟩ : O) 1
    have hs' : (z / z') ^ p + 1 = (z / z' + 1) * s := by simpa using congrArg Subtype.val hs
    have d : O.valuation (z ^ p + z' ^ p) < O.valuation x := by
      rw [show z ^ p + z' ^ p = z' ^ p * ((z / z') ^ p + 1) by rw [div_pow]; field_simp, hs', map_mul, map_mul,
        map_pow, b]
      exact mul_lt_of_lt_one_right w160042 ((mul_le_of_le_one_right' (O.valuation_le_one s)).trans_lt c)
    have := O.valuation.map_sub_lt (O.valuation.map_sub_lt d h) h'
    rw [show z ^ p + z' ^ p - (z ^ p - x) - (z' ^ p - x) = 2 * x by ring, map_mul, h2, one_mul] at this
    exact this.false
  rw [show z⁻¹ + z'⁻¹ = z⁻¹ * (z / z' + 1) by field_simp; ring, map_mul, c, mul_one, map_inv₀, inv_pow, a,
    inv_mul_cancel₀ w160042.ne']

theorem w854948 (hp : Odd p) (p1 : 1 < p) (d1 : ∀ k, Ψ.degreeOf k ≤ p) (d2 : Ψ.totalDegree < 2 * p)
    (hx : 1 < O.valuation x) (h2 : O.valuation 2 = 1) {r : Option (Fin p) → ℂ}
    (h : ∀ z, ∏ B, (z - r B) = (z - x ^ p) * (z ^ p - x) + p * MvPolynomial.aeval ![x, z] Ψ) :
    (∃ B, r B ≠ r none) ∧ ∀ B B', B ≠ B' → O.valuation ((r B)⁻¹ + (r B')⁻¹) ^ p * O.valuation x = 1 := by
  have w160042 := zero_lt_one.trans hx
  have hr (B) := w766869 d1 d2 hx ((h (r B)).symm.trans (Finset.prod_eq_zero (Finset.mem_univ B) (sub_self _)))
  have h0 : ∏ B, O.valuation (r B) = O.valuation x ^ (p + 1) := by
    have a := w542592 d1 d2 hx 0
    have b := congrArg O.valuation (h 0)
    rw [O.valuation.map_add_eq_of_lt_left (by simpa [hp.pos.ne'] using a)] at b
    simpa [hp.pos.ne', pow_succ] using b
  have ne := (lt_self_pow₀ hx p1).ne
  refine ⟨?_, fun B B' n ↦ ?_⟩
  · by_contra! a
    simp only [a, Finset.prod_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at h0
    have e := (pow_left_inj₀ zero_le zero_le p.succ_ne_zero).1 h0
    rcases hr none with b | b
    · exact ne (e.symm.trans b)
    · exact ne (e ▸ small b).symm
  rcases hr B with a | a <;> rcases hr B' with b | b
  · have : ∏ C ∈ {B, B'}, O.valuation (r C) ≤ ∏ C, O.valuation (r C) := by
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun C _ _ ↦ ?_
      rcases hr C with c | c
      · exact c ▸ one_le_pow₀ hx.le
      · by_contra! h1
        exact (small c ▸ pow_le_one₀ zero_le h1.le : O.valuation x ≤ 1).not_gt hx
    rw [Finset.prod_pair n, a, b, h0, ← pow_add] at this
    exact absurd this (pow_lt_pow_right₀ hx (by omega)).not_ge
  · rw [add_comm]
    exact w385538 p1 hx (small b) a
  · exact w385538 p1 hx (small a) b
  · exact w678003 hp hx h2 a b

theorem v718188 (hp : p.Prime) (Γ : Subgroup (RingAut ℂ)) {R : Set ℂ} (f : R.Finite) (hR : ∀ σ ∈ Γ, ∀ z ∈ R, σ z ∈ R)
    {N : ℕ} (hN : ∀ σ ∈ Γ, ∀ z ∈ R, (σ ^ N) z = z) (w069785 : ¬p ∣ N) (hz : z ∈ R) (hz' : z' ∈ R) (n : z ≠ z')
    (w573381 : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → O.valuation (a⁻¹ + b⁻¹) ^ p * O.valuation x = 1) :
    ∃ F m, ¬p ∣ m ∧ (∀ σ ∈ Γ, σ F = F) ∧ O.valuation (F ^ p * x ^ m) = 1 := by
  classical
  have := Fact.mk hp
  let S : SubMulAction Γ ℂ := ⟨R, fun σ a ha ↦ hR σ σ.2 a ha⟩
  have : Finite S := f.to_subtype
  let ρ := MulAction.toPermHom Γ S
  let := Fintype.ofFinite ρ.range
  let a : S := ⟨z, hz⟩
  let b : S := ⟨z', hz'⟩
  refine ⟨∏ q : ρ.range, ((q.1 a : ℂ)⁻¹ + (q.1 b : ℂ)⁻¹), Fintype.card ρ.range, fun h ↦ ?_, fun σ hσ ↦ ?_, ?_⟩
  · obtain ⟨⟨_, σ, rfl⟩, hq⟩ := exists_prime_orderOf_dvd_card p h
    refine w069785 (hq ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext ?_))
    change ρ σ ^ N = 1
    rw [← map_pow]
    ext c
    exact hN σ σ.2 c c.2
  · rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft ⟨_, ⟨σ, hσ⟩, rfl⟩) _ _ fun q ↦ ?_
    rw [map_add, map_inv₀, map_inv₀]
    rfl
  · rw [map_mul, map_pow, map_pow, map_prod, ← Finset.prod_pow, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun q _ ↦ w573381 _ (q.1 a).2 _ (q.1 b).2 fun h ↦ n ?_
    exact congrArg Subtype.val (q.1.injective (Subtype.ext h))

end Val

theorem w527877 {p : ℕ} [Fact p.Prime] (hp : Odd p) {M φ : w892617 p} {c : ZMod p} (hM : IsUnit M.det)
    (tr : φ.trace = 0) (hd : φ.det ≠ 0) (h : M * φ = c • (φ * M)) : M ^ (2 * (p ^ 2 - 1)) = 1 := by
  have c2 : c ^ 2 = 1 := by
    have := congrArg det h
    rw [det_smul, det_mul, det_mul, Fintype.card_fin, mul_comm φ.det] at this
    exact (mul_eq_right₀ (mul_ne_zero hM.ne_zero hd)).1 this.symm
  set N := M ^ 2 with hN
  have h1 : N * φ = φ * N := by
    rw [hN, sq, mul_assoc, h, Matrix.mul_smul, ← mul_assoc, h, smul_mul, smul_smul, ← sq, c2, one_smul, mul_assoc]
  have t : φ 1 1 = -φ 0 0 := by
    rw [trace_fin_two] at tr
    linear_combination tr
  have h2 : N * φ + φ * N = N.trace • φ + (N * φ).trace • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, trace_fin_two, t] <;> ring
  have h3 : φ ^ 2 = (-φ.det) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, det_fin_two, t] <;> ring
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    rw [(Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this] at hp
    exact absurd hp (by decide)
  have h4 : N = (N.trace / 2) • 1 + (-(N * φ).trace / (2 * φ.det)) • φ := by
    have := congrArg (fun A ↦ (-1 / (2 * φ.det)) • (A * φ)) h2
    simp only [← h1, add_mul, mul_assoc, smul_mul, ← sq, h3, Matrix.mul_smul, mul_one, one_mul, smul_add, smul_smul,
      ← add_smul] at this
    rw [show -1 / (2 * φ.det) * (-φ.det + -φ.det) = 1 by field_simp; ring, one_smul] at this
    refine this.trans ?_
    congr 2 <;> field_simp
  obtain ⟨k, hk⟩ := hp
  have h5 : φ ^ p ^ 2 = φ := by
    have : p ^ 2 = 2 * ((p - 1) * (k + 1)) + 1 := by
      rw [hk, Nat.add_sub_cancel]; ring
    rw [this, pow_succ, pow_mul, h3, smul_pow, pow_mul, ZMod.pow_card_sub_one_eq_one (neg_ne_zero.2 hd)]
    simp
  have w911673 : N ^ p ^ 2 = N := by
    generalize N.trace / 2 = a, -(N * φ).trace / (2 * φ.det) = b at h4
    rw [h4, add_pow_char_pow_of_commute _ _ ((Commute.one_left _).smul_left _), smul_pow, smul_pow, h5,
      ZMod.pow_card_pow, ZMod.pow_card_pow, one_pow]
  have u : IsUnit N := ((isUnit_iff_isUnit_det M).2 hM).pow 2
  rw [pow_mul]
  refine u.mul_right_cancel ?_
  rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), w911673, one_mul]

end
end w461327.G
