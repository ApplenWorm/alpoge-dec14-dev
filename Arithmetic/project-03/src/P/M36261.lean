module
public import P.M38771

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private theorem w069066 {L σ : Type*} [Field L] (i : L →+* ℂ)
    (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) (n : ℕ) :
    ∀ Q ∈ I, Q ≠ 0 → Q.support.card = n → ∃ R ∈ I, R ≠ 0 ∧ R.support ⊆ Q.support ∧
      ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → R.map (φ : ℂ →+* ℂ) = R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  classical
  intro Q hQ w307765 hn
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp w307765)
  have hc : Q.coeff m ≠ 0 := mem_support_iff.mp hm
  set Q' := C (Q.coeff m)⁻¹ * Q with hQ'
  have w654261 : Q' ∈ I := I.mul_mem_left _ hQ
  have hcoeff : ∀ k, Q'.coeff k = (Q.coeff m)⁻¹ * Q.coeff k := fun k => coeff_C_mul _ _ _
  have hsupp : Q'.support = Q.support := by
    ext k
    simp [mem_support_iff, hcoeff, hc]
  have hm1 : Q'.coeff m = 1 := by rw [hcoeff]; exact inv_mul_cancel₀ hc
  by_cases h : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → Q'.map (φ : ℂ →+* ℂ) = Q'
  · refine ⟨Q', w654261, fun h0 => ?_, by rw [hsupp], h⟩
    rw [h0] at hm1
    simp at hm1
  · simp only [not_forall, exists_prop] at h
    obtain ⟨φ, hφ, w713276⟩ := h
    set D := Q' - Q'.map (φ : ℂ →+* ℂ) with hD
    have w468990 : D ∈ I := I.sub_mem w654261 (hI φ hφ Q' w654261)
    have hD0 : D ≠ 0 := sub_ne_zero.mpr (Ne.symm w713276)
    have w547519 : ∀ k, D.coeff k = Q'.coeff k - φ (Q'.coeff k) := fun k => by
      simp [hD, coeff_map]
    have w440627 : D.support ⊆ Q.support.erase m := by
      intro k hk
      rw [mem_support_iff] at hk
      rw [Finset.mem_erase]
      constructor
      · rintro rfl
        apply hk
        rw [w547519, hm1, map_one, sub_self]
      · rw [← hsupp, mem_support_iff]
        intro h0
        apply hk
        rw [w547519, h0, map_zero, sub_zero]
    have hlt : D.support.card < n :=
      hn ▸ lt_of_le_of_lt (Finset.card_le_card w440627) (Finset.card_erase_lt_of_mem hm)
    obtain ⟨R, hRI, w221876, hRs, w588089⟩ := ih _ hlt D w468990 hD0 rfl
    exact ⟨R, hRI, w221876, hRs.trans (w440627.trans (Finset.erase_subset _ _)), w588089⟩

private theorem w769590 (hfix : w155914) {L σ : Type} [Field L]
    [NumberField L] (i : L →+* ℂ) (I : Ideal (MvPolynomial σ ℂ)) {R : MvPolynomial σ ℂ}
    (hRI : R ∈ I) (hR : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → R.map (φ : ℂ →+* ℂ) = R) :
    R ∈ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I) := by
  have hrange : R ∈ Set.range (MvPolynomial.map i) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨k, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    refine hfix L i _ fun φ hφ => ?_
    simpa [coeff_map] using congrArg (fun p : MvPolynomial σ ℂ => p.coeff k) (hR φ hφ)
  obtain ⟨q, rfl⟩ := hrange
  exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.mpr hRI)

private theorem w423322 (hfix : w155914) {L σ : Type}
    [Field L] [NumberField L] (i : L →+* ℂ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) (n : ℕ) :
    ∀ P ∈ I, P.support.card = n →
      P ∈ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  classical
  intro P hP hn
  by_cases hP0 : P = 0
  · rw [hP0]
    exact Ideal.zero_mem _
  obtain ⟨R, hRI, w221876, hRs, w588089⟩ := w069066 i I hI _ P hP hP0 rfl
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp w221876)
  have w907243 : R.coeff m ≠ 0 := mem_support_iff.mp hm
  have w806785 := w769590 hfix i I hRI w588089
  set P' := P - C (P.coeff m * (R.coeff m)⁻¹) * R with hP'
  have w947299 : P' ∈ I := I.sub_mem hP (I.mul_mem_left _ hRI)
  have hcoe : ∀ k, P'.coeff k = P.coeff k - P.coeff m * (R.coeff m)⁻¹ * R.coeff k := fun k => by
    rw [hP', coeff_sub, coeff_C_mul]
  have w222810 : P'.support ⊆ P.support.erase m := by
    intro k hk
    rw [mem_support_iff] at hk
    rw [Finset.mem_erase]
    constructor
    · rintro rfl
      apply hk
      rw [hcoe, mul_assoc, inv_mul_cancel₀ w907243, mul_one, sub_self]
    · rw [mem_support_iff]
      intro h0
      apply hk
      have w937202 : R.coeff k = 0 := by
        by_contra h'
        exact mem_support_iff.mp (hRs (mem_support_iff.mpr h')) h0
      rw [hcoe, h0, w937202, mul_zero, sub_zero]
  have hlt : P'.support.card < n :=
    hn ▸ lt_of_le_of_lt (Finset.card_le_card w222810) (Finset.card_erase_lt_of_mem (hRs hm))
  have w342535 := ih _ hlt P' w947299 rfl
  have hsum : P = P' + C (P.coeff m * (R.coeff m)⁻¹) * R := by
    rw [hP', sub_add_cancel]
  rw [hsum]
  exact Ideal.add_mem _ w342535 (Ideal.mul_mem_left _ _ w806785)

theorem w767130 : w127316 := by
  intro hfix L _ _ i ι _ I hI P hP
  exact w423322 hfix i I hI _ P hP rfl

end w439130.w611278
