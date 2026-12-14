import P.M16422

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem w002224 {i : Fin s}
    (hi : β i = (w966123 β : ℂ)) : i ∈ w141269 β := by
  have hρ : 0 ≤ w966123 β := NNReal.coe_nonneg _
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

theorem w586237 (hinj : Function.Injective β)
    (hq : w792472 β) {i₀ i : Fin s} (hi₀ : β i₀ = (w966123 β : ℂ))
    (hi : i ∈ w141269 β) (w713276 : i ≠ i₀) : starRingEnd ℂ (β i) ≠ β i := by
  intro h
  have hρ : (w966123 β : ℂ) ≠ 0 := hi₀ ▸ hq.1 i₀
  have hnorm : ‖β i‖ = w966123 β := (Finset.mem_filter.1 hi).2
  have w401770 : 0 ≤ w966123 β := hnorm ▸ norm_nonneg _
  have w588651 : (β i).im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  have hx : β i = ((β i).re : ℂ) := Complex.ext (by simp) (by simp [w588651])
  rw [hx, Complex.norm_real, Real.norm_eq_abs] at hnorm
  rcases (abs_eq w401770).1 hnorm with h1 | h1
  · exact w713276 (hinj (by rw [hx, hi₀, h1]))
  · refine hq.2 i i₀ w713276 2 two_pos ?_
    rw [hx, hi₀, h1, Complex.ofReal_neg, neg_div, div_self hρ]
    norm_num

theorem w527588 (hinj : Function.Injective β)
    (hq : w792472 β)
    (w005232 : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (w966123 β : ℂ))
    (w059454 : (Q i₀).natDegree = w146320 β Q) (hj : j ∈ w141269 β)
    (w095346 : β j ≠ (w966123 β : ℂ)) (w950678 : (Q j).natDegree = w146320 β Q) :
    3 * w146320 β Q + 3 ≤ w612299 β Q ∧
      Even (w612299 β Q - (w146320 β Q + 1)) := by
  classical
  choose g hg using w005232
  set T := (w141269 β).erase i₀
  have w795580 : ∀ i, (Q (g i)).natDegree = (Q i).natDegree := fun i => by
    rw [(hg i).2]
    exact natDegree_map_eq_of_injective (starRingEnd ℂ).injective _
  have hgg : ∀ i, g (g i) = i := fun i => hinj (by rw [(hg _).1, (hg i).1]; simp)
  have hmem : ∀ i ∈ T, g i ∈ T := by
    intro i hi
    obtain ⟨w713276, w759487⟩ := Finset.mem_erase.1 hi
    refine Finset.mem_erase.2 ⟨fun h => w713276 (hinj ?_), ?_⟩
    · have h1 : starRingEnd ℂ (β i) = β i₀ := by rw [← (hg i).1, h]
      have h2 := congrArg (starRingEnd ℂ) h1
      rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
      rw [h2, hi₀]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [(hg i).1, Complex.norm_conj]
      exact (Finset.mem_filter.1 w759487).2
  have hfix : ∀ i ∈ T, g i ≠ i := by
    intro i hi h
    obtain ⟨w713276, w759487⟩ := Finset.mem_erase.1 hi
    exact w586237 hinj hq hi₀ w759487 w713276 (by rw [← (hg i).1, h])
  have w510295 : i₀ ∈ w141269 β := w002224 hi₀
  have hsplit : w612299 β Q = ((Q i₀).natDegree + 1) + ∑ i ∈ T, ((Q i).natDegree + 1) :=
    (Finset.add_sum_erase _ _ w510295).symm
  have w415066 : j ∈ T := Finset.mem_erase.2 ⟨fun h => w095346 (h ▸ hi₀), hj⟩
  have w286148 : 2 * (w146320 β Q + 1) ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := by
    have hsub : ({j, g j} : Finset (Fin s)) ⊆ T := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact w415066
      · rw [Finset.mem_singleton.1 hi]; exact hmem j w415066
    calc 2 * (w146320 β Q + 1)
        = ∑ i ∈ ({j, g j} : Finset (Fin s)), ((Q i).natDegree + 1) := by
          rw [Finset.sum_pair (hfix j w415066).symm, w795580, w950678]; ring
      _ ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := Finset.sum_le_sum_of_subset hsub
  have heven : Even (∑ i ∈ T, ((Q i).natDegree + 1)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
    refine Finset.sum_involution (fun i _ => g i) (fun i _ => ?_) (fun i hi _ => hfix i hi)
      (fun i hi => hmem i hi) (fun i _ => hgg i)
    rw [w795580]
    exact CharTwo.add_self_eq_zero _
  rw [hsplit, w059454]
  refine ⟨by omega, ?_⟩
  rwa [Nat.add_sub_cancel_left]

theorem w374012 : w339079 := by
  intro hcan w432456 w286148 k H a u hrec r hr s β Q w365541 hs hst w760782
  obtain ⟨-, hq, w005232⟩ := hcan k H a u hrec r hr s β Q w365541
  obtain ⟨i₀, hi₀, w059454⟩ := w432456 k H a u hrec r hr s β Q w365541 hs w760782
  obtain ⟨he, j, hj, w095346, w950678⟩ := w286148 k H a u hrec r hr s β Q w365541 hs hst w760782
  obtain ⟨w112245, t, ht⟩ :=
    w527588 w365541.1 hq w005232 hi₀ w059454 hj w095346 w950678
  omega

end w439130.v447140.v204334
