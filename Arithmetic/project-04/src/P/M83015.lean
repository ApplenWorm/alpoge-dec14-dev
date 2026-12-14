module
public import P.M54810

@[expose] public section

namespace w862880

theorem w605784 {p : ℕ} (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (hg : g.det = 1)
    (hc₀ : IsUnit (g 1 0)) {T : ℕ} (s : Finset ℕ)
    (hs : ∀ c ∈ s, 2 ≤ c ∧ c ≤ T ∧ (c : ZMod p) = g 1 0) :
    ∑ c ∈ s, w775424 p c (g 0 0) (g 1 1) ≤ v655071 p g T := by
  classical
  unfold v655071 w775424
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun x => ![![(x.2.1 : ℤ), ((x.2.1 * x.2.2 - 1) / x.1 : ℕ)], ![(x.1 : ℤ), (x.2.2 : ℤ)]]) ?_ ?_
  · rintro ⟨c, a, d⟩ hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨hcs, ⟨ha, hd⟩, w245098, w630299, htd⟩ := hx
    obtain ⟨w009678, w251034, hcg⟩ := hs c hcs
    have w437290 : 1 ≤ a * d := by
      rcases Nat.eq_zero_or_pos (a * d) with h | h
      · rw [h] at w245098
        have h1 := (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp w245098
        have h2 := Nat.le_of_dvd Nat.one_pos h1
        omega
      · exact h
    have hdvd : c ∣ a * d - 1 := (Nat.modEq_iff_dvd' w437290).mp w245098.symm
    set b := (a * d - 1) / c with hb
    have hcb : c * b = a * d - 1 := Nat.mul_div_cancel' hdvd
    have hbc : b < c := by
      by_contra h
      have h1 : c * c ≤ c * b := Nat.mul_le_mul_left c (Nat.le_of_not_lt h)
      have h2 : a * d < c * c := Nat.mul_lt_mul'' ha hd
      omega
    have w746082 : (b : ZMod p) = g 0 1 := by
      have h1 : ((c * b : ℕ) : ZMod p) = ((a * d - 1 : ℕ) : ZMod p) := by rw [hcb]
      push_cast [Nat.cast_sub w437290] at h1
      rw [hcg, w630299, htd] at h1
      have w557112 := hg
      rw [Matrix.det_fin_two] at w557112
      apply hc₀.mul_left_cancel
      rw [h1, ← w557112]
      ring
    have w577920 : ((c * b : ℕ) : ℤ) = ((a * d - 1 : ℕ) : ℤ) := by rw [hcb]
    push_cast [Nat.cast_sub w437290] at w577920
    beta_reduce
    rw [← hb, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      fin_cases i <;> fin_cases j <;> simp <;> omega
    · change Matrix.det !![(a : ℤ), (b : ℤ); (c : ℤ), (d : ℤ)] = 1
      rw [Matrix.det_fin_two_of]
      linarith
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [w630299, htd, hcg, w746082]
  · rintro ⟨c, a, d⟩ _ ⟨c', a', d'⟩ _ h
    have w754179 := congrFun (congrFun h 1) 0
    have w783849 := congrFun (congrFun h 0) 0
    have w206190 := congrFun (congrFun h 1) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at w754179 w783849 w206190
    subst w754179 w783849 w206190
    rfl

end w862880
