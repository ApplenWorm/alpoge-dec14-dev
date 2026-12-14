module
public import P.M64160

@[expose] public section

noncomputable section
namespace w387988.w898504.w363232
open Finset NumberField Module Height Polynomial
open scoped Classical

private lemma w125495 {K : Type} [Field K] [NumberField K] (φ : K →+* ℂ) (x : K) :
    ‖φ x‖ ≤ mulHeight₁ x := by
  rw [NumberField.mulHeight₁_eq]
  set w := InfinitePlace.mk φ
  have hw : ‖φ x‖ = w x := (InfinitePlace.apply φ x).symm
  have w313712 : ∀ v : InfinitePlace K, 1 ≤ max (v x) 1 ^ v.mult := fun v ↦ one_le_pow₀ (le_max_right _ _)
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 := one_le_finprod fun _ ↦ le_max_right ..
  have w728137 : 1 ≤ ∏ v ∈ univ.erase w, max (v x) 1 ^ v.mult := one_le_prod₀ fun v _ ↦ w313712 v
  calc ‖φ x‖ ≤ max (w x) 1 := hw ▸ le_max_left _ _
    _ ≤ max (w x) 1 ^ w.mult := le_self_pow₀ (le_max_right _ _) w.mult_ne_zero
    _ ≤ max (w x) 1 ^ w.mult * ∏ v ∈ univ.erase w, max (v x) 1 ^ v.mult :=
        le_mul_of_one_le_right (zero_le_one.trans (w313712 w)) w728137
    _ = ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := mul_prod_erase univ (fun v ↦ max (v x) 1 ^ v.mult) (mem_univ w)
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (one_le_prod₀ fun v _ ↦ w313712 v)) hfin

theorem w193884 : w077733 := by
  intro r H K _ _ U hr hU
  set B : ℝ := (2 : ℝ) ^ (2 * H * r) with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  set C : ℕ := 2 ^ (4 * H * r * r + r) with w517777
  have hC : (B ^ 2) ^ r * 2 ^ r ≤ (C : ℝ) := by
    rw [hB, w517777]; push_cast
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact le_of_eq (congrArg _ (by ring))
  let poly : (Fin (r + 1) → ℤ) → ℚ[X] := fun c ↦ ∑ i : Fin (r + 1), monomial (i : ℕ) ((c i : ℤ) : ℚ)
  let T : Finset (ℕ × ℚ[X]) :=
    range (2 ^ (2 * H * r) + 1) ×ˢ (Fintype.piFinset fun _ : Fin (r + 1) ↦ Icc (-(C : ℤ)) C).image poly
  have hd : 0 < finrank ℚ K := finrank_pos
  let key : K → ℕ × ℚ[X] := fun x ↦
    (Algebra.natDenominator x, minpoly ℚ ((Algebra.natDenominator x : K) * x))
  have hmul : ∀ x ∈ U, mulHeight₁ x ≤ B := by
    intro x hx
    have h1 : logHeight₁ x ≤ H * finrank ℚ K := (div_le_iff₀ (by exact_mod_cast hd)).1 (hU x hx)
    have h2 : (H : ℝ) * finrank ℚ K ≤ H * r :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (Nat.cast_nonneg _)
    have h3 : (H : ℝ) * r ≤ Real.log B := by
      rw [hB, Real.log_pow]; push_cast
      have := Real.log_two_gt_d9
      have : (0 : ℝ) ≤ H * r := by positivity
      nlinarith
    rw [← Real.log_le_log_iff (mulHeight₁_pos x) (by rw [hB]; positivity)]
    exact h1.trans (h2.trans h3)
  have hint : ∀ x : K, IsIntegral ℤ ((Algebra.natDenominator x : K) * x) := fun x ↦ by
    simpa [nsmul_eq_mul] using Algebra.isIntegral_natDenominator_smul x
  have hden : ∀ x : K, Algebra.natDenominator x ≠ 0 := fun x ↦ by
    obtain ⟨n, hn, -, hnx⟩ := exists_nat_le_mulHeight₁ x
    rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff] at hnx
    rintro h
    exact hn (Nat.eq_zero_of_zero_dvd (h ▸ hnx))
  have w795580 : ∀ y : K, (minpoly ℚ y).natDegree ≤ r := fun y ↦ (minpoly.natDegree_le y).trans hr
  have w036682 : ∀ x ∈ U, key x ∈ T := by
    intro x hx
    set n := Algebra.natDenominator x
    set y : K := (n : K) * x
    have hn : (n : ℝ) ≤ B := (natDenominator_le_mulHeight₁ x).trans (hmul x hx)
    refine mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (by rw [hB] at hn; exact_mod_cast hn)), ?_⟩
    have hconj : ∀ φ : K →+* ℂ, ‖φ y‖ ≤ B ^ 2 := fun φ ↦ by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
      exact mul_le_mul hn ((w125495 φ x).trans (hmul x hx)) (norm_nonneg _)
        (zero_le_one.trans hB1)
    have hcoeff : ∀ i, ‖(minpoly ℚ y).coeff i‖ ≤ C := fun i ↦ by
      refine (NumberField.Embeddings.coeff_bdd_of_norm_le hconj i).trans ?_
      refine le_trans ?_ hC
      have w347809 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
      rw [max_eq_left w347809]
      refine mul_le_mul (pow_le_pow_right₀ w347809 hr) ?_ (Nat.cast_nonneg _) (by positivity)
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hr)
    have w512847 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hint x)
    refine mem_image.2 ⟨fun i ↦ (minpoly ℤ y).coeff i, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i ↦ mem_Icc.2 (abs_le.1 ?_)
      have := hcoeff i
      rw [w512847, coeff_map] at this
      have : |((minpoly ℤ y).coeff i : ℝ)| ≤ (C : ℝ) := by
        simpa [Rat.norm_cast_real, Int.norm_eq_abs] using this
      exact_mod_cast this
    · show _ = minpoly ℚ y
      rw [(minpoly ℚ y).as_sum_range' (r + 1) (Nat.lt_succ_of_le (w795580 y)), ← Fin.sum_univ_eq_sum_range]
      show ∑ i : Fin (r + 1), monomial (i : ℕ) (((minpoly ℤ y).coeff i : ℤ) : ℚ) = _
      refine sum_congr rfl fun i _ ↦ ?_
      rw [w512847, coeff_map]
      rfl
  have w423081 : ∀ a ∈ U.image key, #{x ∈ U | key x = a} ≤ r := by
    intro a ha
    obtain ⟨x₀, -, rfl⟩ := mem_image.1 ha
    set p := minpoly ℚ ((Algebra.natDenominator x₀ : K) * x₀)
    have hp : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
    have hn : (Algebra.natDenominator x₀ : K) ≠ 0 := by exact_mod_cast hden x₀
    calc #{x ∈ U | key x = key x₀} ≤ #(p.map (algebraMap ℚ K)).roots.toFinset := by
          refine card_le_card_of_injOn (fun x ↦ (Algebra.natDenominator x₀ : K) * x) ?_ ?_
          · intro x hx
            obtain ⟨-, hkx⟩ := mem_filter.1 (mem_coe.1 hx)
            simp only [key, Prod.mk.injEq] at hkx
            rw [mem_coe, Multiset.mem_toFinset, mem_roots_map hp]
            have := minpoly.aeval ℚ ((Algebra.natDenominator x : K) * x)
            rw [hkx.2, hkx.1, aeval_def] at this
            exact this
          · intro x _ x' _ h
            exact mul_left_cancel₀ hn h
      _ ≤ Multiset.card (p.map (algebraMap ℚ K)).roots := Multiset.toFinset_card_le _
      _ ≤ (p.map (algebraMap ℚ K)).natDegree := card_roots' _
      _ = p.natDegree := natDegree_map _
      _ ≤ r := w795580 _
  have hUT : #U ≤ r * #T :=
    calc #U ≤ r * #(U.image key) := card_le_mul_card_image U r w423081
      _ ≤ r * #T := Nat.mul_le_mul_left _ (card_le_card fun a ha ↦ by
          obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
          exact w036682 x hx)

  have hT : #T ≤ (2 ^ (2 * H * r) + 1) * (2 * C + 1) ^ (r + 1) := by
    refine (card_product _ _).le.trans (Nat.mul_le_mul (by rw [card_range]) (card_image_le.trans ?_))
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    exact le_of_eq (congrArg (· ^ (r + 1)) (by omega))
  have w821773 : 1 ≤ C := Nat.one_le_two_pow
  have h4 : 2 ^ (4 * H * r * r + r + 2) = 4 * C := by rw [w517777, pow_add]; ring
  have w221389 : 2 * C + 1 ≤ 2 ^ (4 * H * r * r + r + 2) := by omega
  have hB' : 2 ^ (2 * H * r) + 1 ≤ 2 ^ (2 * H * r + 1) := by
    have := @Nat.one_le_two_pow (2 * H * r)
    rw [pow_succ]; omega
  calc #U ≤ r * #T := hUT
    _ ≤ 2 ^ r * (2 ^ (2 * H * r + 1) * (2 ^ (4 * H * r * r + r + 2)) ^ (r + 1)) :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (hT.trans (Nat.mul_le_mul hB' (Nat.pow_le_pow_left w221389 _)))
    _ = 2 ^ (r + (2 * H * r + 1 + (4 * H * r * r + r + 2) * (r + 1))) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (10 * (r + 1) ^ 3 * (H + 1)) := Nat.pow_le_pow_right (by norm_num) (by
        nlinarith [Nat.zero_le (H * r ^ 3), Nat.zero_le (H * r ^ 2), Nat.zero_le (H * r), Nat.zero_le (r ^ 3),
          Nat.zero_le (r ^ 2)])

end w387988.w898504.w363232
