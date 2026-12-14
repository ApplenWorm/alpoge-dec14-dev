import P.M91932

noncomputable section
namespace w439130.v861911.w071360
open NumberField V V.v878938

theorem w844370 : w676294 := by
  intro hL S Λ lead hl F _ _ x v h hN hΛ w
  classical
  have w169478 : (1 : ℝ) ≤ (Fintype.card S.σ : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card S.σ)]
  obtain ⟨w283160, I, -, -, hle, hxb, hsup, hfr⟩ :=
    hL S Λ lead hl F x v h hN hΛ w.1 _ w169478 (w458312.w037014 S w.1)
  set c : S.σ → Fin 3 := fun t =>
    if I t ∈ Λ then 0 else if x (I t) / x (w283160 (S.β (.inl t))) + 1 = 0 then 2 else 1 with hc
  have w144612 : ∀ t, (((c t : ℕ)) : F) =
      if I t ∈ Λ then 0 else if x (I t) / x (w283160 (S.β (.inl t))) + 1 = 0 then 2 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hc0 : ∀ t : S.v810589 lead, I t.1 ∈ Λ → c t.1 = 0 := fun t ht => by simp [hc, ht]
  have hu : ∀ t, S.w794167 lead x (w283160, I, c) t ≠ 0 := by
    intro t
    simp only [System.w794167, w144612]
    split_ifs with w185201 h0
    · rw [add_zero]
      exact div_ne_zero (hΛ _ w185201) (hxb t)
    · intro h2
      have : (1 : F) = 0 := by linear_combination h2 - h0
      exact one_ne_zero this
    · exact h0
  have hu3 : ∀ t : S.v810589 lead,
      (if I t.1 ∈ Λ then 1 else w.1 (S.w794167 lead x (w283160, I, c) t)) ≤ 3 := by
    intro t
    split_ifs with w185201
    · norm_num
    simp only [System.w794167, w144612, w185201, ↓reduceIte]
    have hr : w.1 (x (I t) / x (w283160 (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    have h2 : w.1 (2 : F) ≤ 2 := by
      calc w.1 (2 : F) = w.1 (1 + 1) := by norm_num
        _ ≤ w.1 1 + w.1 1 := w.1.add_le _ _
        _ = 2 := by rw [map_one]; norm_num
    split_ifs
    · linarith [w.1.add_le (x (I t) / x (w283160 (S.β (.inl t)))) 2]
    · linarith [w.1.add_le (x (I t) / x (w283160 (S.β (.inl t)))) 1, map_one w.1]
  obtain ⟨w632629, hbound⟩ := hfr c hc0 hu
  refine ⟨(w283160, I, c), ⟨w632629, hu⟩, fun I' J' hI' hJ' => ?_⟩
  have w728137 : ∏ t : S.v810589 lead, (if I t.1 ∈ Λ then 1 else w.1 (S.w794167 lead x (w283160, I, c) t)) ≤
      3 ^ Fintype.card S.σ := by
    calc ∏ t : S.v810589 lead, (if I t.1 ∈ Λ then 1 else w.1 (S.w794167 lead x (w283160, I, c) t))
          ≤ ∏ _t : S.v810589 lead, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun t _ => by split_ifs <;> simp) (fun t _ => hu3 t)
      _ = 3 ^ Fintype.card (S.v810589 lead) := by simp
      _ ≤ 3 ^ Fintype.card S.σ := pow_le_pow_right₀ (by norm_num) (Fintype.card_subtype_le _)
  have hP : 0 ≤ ∏ s, w.1 (x (w283160 (S.β (.inl s)))) := Finset.prod_nonneg fun s _ => w.1.nonneg _
  have w336326 : (0 : ℝ) ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ := by positivity
  calc w (w544777 Λ x v I' J') = w.1 (w544777 Λ x v I' J') := rfl
    _ ≤ _ := hbound I' J' hI' hJ'
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ *
        ((∏ s, w.1 (x (w283160 (S.β (.inl s))))) * 3 ^ Fintype.card S.σ *
          w.1 (S.w105166 lead x v (w283160, I, c))) := by
      gcongr
    _ = _ := by
      simp only [InfinitePlace.coe_apply, hsup]
      ring

end w439130.v861911.w071360
