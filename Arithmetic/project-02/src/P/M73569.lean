import P.M02111

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

theorem w773751 : w245465 := by
  intro T hR hF hG hM F K _ _ _ _ _ _ n C X s N g ν b l W e v₀ t κ hP hg h2 hW w499687 hl hc he w573381 ht hκ w013595 hn
  obtain ⟨G, w979360, G2⟩ := hG F K n C X s N g ν b l W hP hg h2 hW hl hc
  have a₀ : w652623 v₀ l := ⟨w573381, t, ht, w013595⟩
  obtain ⟨β₀, hβ₀⟩ := T.w762185 w687479 v₀ (w448604 w573381)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → w623087 v₀ X b w f δ →
      w623087 v₀ X b w f' δ' → (∀ j, C.v542217 F (f j)) → (∀ j, C.v542217 F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 w570428 r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun w687479).1
        (show f' i ∈ Submodule.span w687479 (.range f) by rw [n1.1, ← w570428.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have w747348 := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have w583709 := (w570428.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → w687479) j • f' j = f' i by simp [Pi.single_apply]] at w583709
      rw [ha] at w747348
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← w013595, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact w747348.trans (mul_le_mul_of_nonneg_left (w583709.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (w378149 v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have w043592 : ∀ w ∈ W, w623087 v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).w305471 w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (w043592 w hw) (he w hw) (w979360 w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c hc => ?_⟩
  have good : ∀ v β, w652623 v l → ⇑v = v115716 β → w767388 β X b W (v481252 e c) ν := fun v β w573381 hβ => by
    refine hM K X s b hP.branch β W g ν G _ w499687 (G2 v β w573381 hβ) fun w hw => ?_
    obtain ⟨c', w747348, w583709⟩ := co w hw _ _ 0 _ (zero_add _) (w043592 w hw) (hn w hw) (w979360 w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => β.map_sum_lt one_ne_zero fun j _ => ?_,
      fun i => ?_⟩
    · rw [← NNReal.coe_lt_one]
      change v115716 β _ < 1
      rw [← hβ, w573381.v277543, map_mul]
      refine (mul_le_mul_of_nonneg_left (w747348 j k) (apply_nonneg _ _)).trans_lt ?_
      rw [← lt_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg]
      exact hc w hw i j
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← w583709]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  refine ⟨fun w hw h => ?_, good⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F w687479)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).w305471 w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end w439130.w893729.v010040
