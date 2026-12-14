import P.M91932

noncomputable section
namespace w439130.v861911.w071360
open w313156 NumberField Height MvPolynomial Module V V.v878938 Finset

private theorem w339595 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {a : F}
    (ha : w a < 1) : w (a + 1) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w _ _).trans (max_le ha.le (by simp))
  · by_contra h2
    push_neg at h2
    have h3 : w (1 : F) ≤ max (w (a + 1)) (w (-a)) := by
      have := FinitePlace.add_le w (a + 1) (-a)
      simpa using this
    rw [map_one, map_neg_eq_map] at h3
    have := max_lt h2 ha
    linarith

open Classical in
theorem w282908 : w707387 := by
  intro hLP S Λ lead hl F _ _ x v h hN hΛ w
  obtain ⟨w283160, I, hI, hbl, hle, hxb, hsup, hfr⟩ := hLP S Λ lead hl F x v h hN hΛ w.1 1 le_rfl
    (fun f m hm hf => by rw [one_mul]; exact w458312.w266678 w univ f m hm hf)
  set c : S.σ → Fin 3 := fun t =>
    if I t ∈ Λ then 0 else if w (x (I t) / x (w283160 (S.β (.inl t)))) = 1 then 0 else 1 with hc
  have w144612 : ∀ t, (((c t : ℕ)) : F) =
      if I t ∈ Λ then 0 else if w (x (I t) / x (w283160 (S.β (.inl t)))) = 1 then 0 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hr : ∀ t, w (x (I t) / x (w283160 (S.β (.inl t)))) ≤ 1 := fun t => by
    rw [map_div₀]
    exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
  have hout : ∀ t : S.v810589 lead, I t.1 ∉ Λ → w (S.w794167 lead x (w283160, I, c) t) = 1 := by
    intro t ht
    simp only [System.w794167, w144612, if_neg ht]
    split_ifs with h1
    · simpa using h1
    · exact w339595 w (lt_of_le_of_ne (hr t.1) h1)
  have w660186 : ∀ t : S.v810589 lead, I t.1 ∈ Λ →
      S.w794167 lead x (w283160, I, c) t = x (I t.1) / x (w283160 (S.β (.inl t.1))) := by
    intro t ht
    simp only [System.w794167, w144612, if_pos ht]
    simp
  have hu : ∀ t, S.w794167 lead x (w283160, I, c) t ≠ 0 := by
    intro t
    by_cases ht : I t.1 ∈ Λ
    · rw [w660186 t ht]
      exact div_ne_zero (hΛ _ ht) (hxb t.1)
    · intro h0
      have := hout t ht
      rw [h0, map_zero] at this
      exact zero_ne_one this
  have hc0 : ∀ t : S.v810589 lead, I t.1 ∈ Λ → c t.1 = 0 := fun t ht => by simp [hc, ht]
  obtain ⟨w632629, hbound⟩ := hfr c hc0 hu
  refine ⟨(w283160, I, c), ⟨w632629, hu⟩, ?_, fun I' J' hI' hJ' => ?_⟩
  · rintro ⟨t, ht⟩
    by_cases w185201 : I t.1 ∈ Λ
    · refine ⟨I t.1, w185201, w283160 (S.β (.inl t.1)), (hbl t.1).trans (hI t.1).symm, ?_⟩
      rw [w660186 t w185201] at ht
      have hlt := lt_of_le_of_ne (hr t.1) ht
      rw [map_div₀] at hlt
      exact (div_lt_one (w.1.pos (hxb t.1))).mp hlt
    · exact absurd (hout t w185201) ht
  · have hU : (∏ t : S.v810589 lead, if I t.1 ∈ Λ then 1 else w.1 (S.w794167 lead x (w283160, I, c) t)) = 1 :=
      Finset.prod_eq_one fun t _ => by
        split_ifs with ht
        · rfl
        · exact hout t ht
    calc w (w544777 Λ x v I' J') = w.1 (w544777 Λ x v I' J') := rfl
      _ ≤ _ := hbound I' J' hI' hJ'
      _ = _ := by
        rw [hU]
        simp only [FinitePlace.coe_apply, hsup, one_pow, one_mul, mul_one]

end w439130.v861911.w071360
