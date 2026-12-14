import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M02834

noncomputable section

namespace w439130.w705092.Cone

open MvPolynomial Module w439130.V w439130.V.w618655 w374723
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

namespace w427155

variable {K : Type} [Field K] (O : ValuationSubring K)

lemma w596215 {ι : Type} [DecidableEq ι] (s : Finset ι) (t : ι → K) (hs : ∑ i ∈ s, t i = 0)
    (w271445 : ι) (hj0 : w271445 ∈ s) (ht : t w271445 ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ t j ≠ 0 ∧ O.valuation (t i) = O.valuation (t j) := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun i => O.valuation (t i)) ⟨w271445, hj0⟩
  have hj' : O.valuation (t j) ≠ 0 := by
    intro h
    have h0 : O.valuation (t w271445) = 0 := le_antisymm (h ▸ hmax w271445 hj0) zero_le
    exact ht ((Valuation.zero_iff _).1 h0)
  by_contra hno
  push_neg at hno
  have hlt : ∀ i ∈ s \ {j}, O.valuation (t i) < O.valuation (t j) := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    refine lt_of_le_of_ne (hmax i hi.1) ?_
    exact hno i hi.1 j hj hi.2 (fun h => hj' (by rw [h, map_zero]))
  have := Valuation.map_sum_eq_of_lt O.valuation hj hlt
  rw [hs, map_zero] at this
  exact hj' this.symm

lemma w364823 {L : Type} [Field L] [Algebra L K] (p : Polynomial L) (hp : p ≠ 0) (x : K)
    (hx : x ≠ 0) (w432456 : Polynomial.aeval x p = 0) :
    ∃ i j, i < j ∧ j ≤ p.natDegree ∧ p.coeff i ≠ 0 ∧ p.coeff j ≠ 0 ∧
      O.valuation (algebraMap L K (p.coeff i)) * O.valuation x ^ i =
        O.valuation (algebraMap L K (p.coeff j)) * O.valuation x ^ j := by
  classical
  rw [Polynomial.aeval_eq_sum_range] at w432456
  set t : ℕ → K := fun i => p.coeff i • x ^ i with ht
  have hlead : t p.natDegree ≠ 0 := by
    simp only [ht, Algebra.smul_def]
    exact mul_ne_zero ((map_ne_zero _).2 (Polynomial.leadingCoeff_ne_zero.2 hp)) (pow_ne_zero _ hx)
  obtain ⟨i, hi, j, hj, hij, w271128, w573381⟩ :=
    w596215 O _ t w432456 _ (Finset.self_mem_range_succ _) hlead
  have hti : t i ≠ 0 := by
    intro h
    rw [h, map_zero] at w573381
    exact w271128 ((Valuation.zero_iff _).1 w573381.symm)
  have hc : ∀ k, t k ≠ 0 → p.coeff k ≠ 0 := by
    intro k hk h
    apply hk
    simp [ht, h]
  have hv' : ∀ k, O.valuation (t k) =
      O.valuation (algebraMap L K (p.coeff k)) * O.valuation x ^ k := by
    intro k
    simp [ht, Algebra.smul_def, map_mul, map_pow]
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, hj, hc i hti, hc j w271128, by rw [← hv', ← hv', w573381]⟩
  · exact ⟨j, i, h, hi, hc j w271128, hc i hti, by rw [← hv', ← hv', w573381]⟩

variable [CharZero K]

lemma w303863 {m : ℕ} (z : Fin m → K)
    (hz : ∀ P : MvPolynomial (Fin m) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1)
    (π₀ : K) (h0 : π₀ ≠ 0) (h1 : O.valuation π₀ < 1) (P : MvPolynomial (Option (Fin m)) ℚ)
    (hP : P ≠ 0) :
    ∃ k : ℕ, O.valuation (aeval (fun o : Option (Fin m) => o.elim π₀ z) P) =
      O.valuation π₀ ^ k := by
  classical
  have hcomp : aeval (fun o : Option (Fin m) => o.elim π₀ z) P =
      Polynomial.eval₂ (aeval z).toRingHom π₀ (optionEquivLeft ℚ (Fin m) P) := by
    have : aeval (fun o : Option (Fin m) => o.elim π₀ z) =
        (Polynomial.aevalTower (aeval z) π₀).comp (optionEquivLeft ℚ (Fin m)).toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
    rw [this]
    rfl
  set Q := optionEquivLeft ℚ (Fin m) P with hQ
  have w307765 : Q ≠ 0 := by
    rw [hQ]
    intro h
    exact hP ((optionEquivLeft ℚ (Fin m)).injective (by rw [h, map_zero]))
  have hπ : 0 < O.valuation π₀ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  rw [hcomp, Polynomial.eval₂_eq_sum_range]
  refine ⟨Q.natTrailingDegree, ?_⟩
  have hk : Q.natTrailingDegree ∈ Finset.range (Q.natDegree + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Polynomial.natTrailingDegree_le_natDegree (p := Q)
  have htc : Q.coeff Q.natTrailingDegree ≠ 0 :=
    (Polynomial.trailingCoeff_nonzero_iff_nonzero (p := Q)).2 w307765
  rw [Valuation.map_sum_eq_of_lt _ hk]
  · rw [map_mul, map_pow]
    erw [hz _ htc]
    rw [one_mul]
  · intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    by_cases hci : Q.coeff i = 0
    · rw [hci, map_zero, zero_mul, map_zero, map_mul, map_pow]
      erw [hz _ htc]
      rw [one_mul]
      exact pow_pos hπ _
    · have hki : Q.natTrailingDegree < i :=
        lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero hci) (Ne.symm hi.2)
      rw [map_mul, map_pow, map_mul, map_pow]
      erw [hz _ htc, hz _ hci]
      rw [one_mul, one_mul]
      exact pow_lt_pow_right_of_lt_one₀ hπ h1 hki

lemma w202672 {m : ℕ} (z : Fin m → K)
    (hz : ∀ P : MvPolynomial (Fin m) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1)
    (π₀ : K) (h0 : π₀ ≠ 0) (h1 : O.valuation π₀ < 1) (l : K)
    (hl : l ∈ IntermediateField.adjoin ℚ (Set.range (fun o : Option (Fin m) => o.elim π₀ z)))
    (w308160 : l ≠ 0) : ∃ k : ℤ, O.valuation l = O.valuation π₀ ^ k := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hl
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨R, rfl⟩ := hs
  obtain ⟨hP, hR⟩ := div_ne_zero_iff.1 w308160
  obtain ⟨a, ha⟩ := w303863 O z hz π₀ h0 h1 P (by rintro rfl; exact hP (map_zero _))
  obtain ⟨b, hb⟩ := w303863 O z hz π₀ h0 h1 R (by rintro rfl; exact hR (map_zero _))
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [map_div₀]
  erw [ha, hb]
  rw [zpow_sub₀ ((Valuation.ne_zero_iff _).2 h0), zpow_natCast, zpow_natCast]

end w427155

open w427155 in
theorem w427155 : w970938 := by
  intro n X O hO
  obtain ⟨-, w713276, z, -, hz⟩ := hO
  obtain ⟨x0, hx0⟩ : ∃ x, x ∉ O := by
    by_contra h
    push_neg at h
    exact w713276 (eq_top_iff.2 fun x _ => h x)
  have w059461 : x0 ≠ 0 := fun h => hx0 (h ▸ O.zero_mem)
  set π₀ := x0⁻¹ with hπ₀
  have h0 : π₀ ≠ 0 := inv_ne_zero w059461
  have h1 : O.valuation π₀ < 1 := by
    rw [hπ₀, map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff x0).1 hx0))
  have hπ : 0 < O.valuation π₀ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  set f : Option (Fin (n - 1)) → X.K := fun o => o.elim π₀ z with hf
  have hind : AlgebraicIndependent ℚ f := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hP0
    obtain ⟨k, hk⟩ := w303863 O z hz π₀ h0 h1 P hP0
    rw [hP, map_zero] at hk
    exact pow_ne_zero k hπ.ne' hk.symm
  have hb : IsTranscendenceBasis ℚ f := by
    refine hind.isTranscendenceBasis_of_trdeg_le_of_finite ?_
    rw [← X.basis.cardinalMk_eq_trdeg]
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Fintype.card_option]
    exact_mod_cast (by omega : n ≤ n - 1 + 1)
  set L := IntermediateField.adjoin ℚ (Set.range f) with hL
  have : Algebra.IsAlgebraic L X.K := hb.isAlgebraic_field
  obtain ⟨S, hS⟩ := X.fg
  have hS' : IntermediateField.adjoin L (S : Set X.K) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ hS
  have hfin : FiniteDimensional L (IntermediateField.adjoin L (S : Set X.K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : FiniteDimensional L X.K := by
    rw [hS'] at hfin
    exact LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv
  set N := (Module.finrank L X.K).factorial with hN
  have w128625 : 0 < N := Nat.factorial_pos _
  have key : ∀ x : X.K, x ≠ 0 → ∃ m : ℤ, O.valuation x ^ N = O.valuation π₀ ^ m := by
    intro x hx
    have hp := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := L) x)
    obtain ⟨i, j, hij, w080892, hci, hcj, w573381⟩ :=
      w364823 O (minpoly L x) hp x hx (minpoly.aeval L x)
    have w107972 : ∀ c : L, c ≠ 0 → ∃ m : ℤ, O.valuation (algebraMap L X.K c) = O.valuation π₀ ^ m :=
      fun c hc => w202672 O z hz π₀ h0 h1 (c : X.K) c.2 (by simpa using hc)
    obtain ⟨a, ha⟩ := w107972 _ hci
    obtain ⟨b, hb'⟩ := w107972 _ hcj
    have hx' : O.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hπ' : O.valuation π₀ ≠ 0 := hπ.ne'
    rw [ha, hb', show j = i + (j - i) by omega, pow_add] at w573381
    have hab : O.valuation π₀ ^ a = O.valuation π₀ ^ b * O.valuation x ^ (j - i) := by
      apply mul_right_cancel₀ (pow_ne_zero i hx')
      rw [w573381, mul_assoc, mul_comm (O.valuation x ^ i)]
    have hd : O.valuation x ^ (j - i) = O.valuation π₀ ^ (a - b) := by
      rw [zpow_sub₀ hπ', hab, mul_div_cancel_left₀ _ (zpow_ne_zero _ hπ')]
    have hdvd : (j - i) ∣ N :=
      Nat.dvd_factorial (by omega)
        (le_trans (Nat.sub_le _ _) (w080892.trans (minpoly.natDegree_le x)))
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨(a - b) * q, by rw [hq, pow_mul, hd, ← zpow_natCast, ← zpow_mul]⟩
  classical
  have hex : ∃ k : ℕ, ∃ x : X.K, x ≠ 0 ∧ O.valuation x < 1 ∧
      O.valuation x ^ N = O.valuation π₀ ^ (k : ℤ) :=
    ⟨N, π₀, h0, h1, by rw [zpow_natCast]⟩
  obtain ⟨π, w452736, w237831, w130830⟩ := Nat.find_spec hex
  refine ⟨π, w452736, w237831, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · rw [hy0, zero_div]
    exact O.zero_mem
  obtain ⟨m, hm⟩ := key y hy0
  have w155656 : 0 ≤ m := by
    by_contra hle
    push_neg at hle
    have h2 : 1 ≤ O.valuation π₀ ^ m := one_le_zpow_of_nonpos₀ hπ h1.le hle.le
    have h3 : O.valuation y ^ N < 1 := pow_lt_one₀ zero_le hy w128625.ne'
    rw [hm] at h3
    exact absurd h3 (not_lt.2 h2)
  have hle : Nat.find hex ≤ m.toNat :=
    Nat.find_min' hex ⟨y, hy0, hy, by rw [Int.toNat_of_nonneg w155656]; exact hm⟩
  have w814072 : O.valuation y ^ N ≤ O.valuation π ^ N := by
    rw [hm, w130830]
    exact zpow_le_zpow_right_of_le_one₀ hπ h1.le (by omega)
  have hle' : O.valuation y ≤ O.valuation π :=
    le_of_pow_le_pow_left₀ w128625.ne' zero_le w814072
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ hle' zero_le

end w439130.w705092.Cone
