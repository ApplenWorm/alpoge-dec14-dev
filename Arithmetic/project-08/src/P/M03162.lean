module
public import P.M99718

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

private lemma w124754 {F : Type} [Field F] {p : F[X]} (hp : p ≠ 0) :
    {x : F | p.eval x = 0}.encard ≤ p.natDegree := by
  classical
  have hs : {x : F | p.eval x = 0} = ↑p.roots.toFinset := by
    ext x; simp [mem_roots hp]
  rw [hs, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans (card_roots' p)

lemma w028217 {F : Type} [Field F] (a b : F) :
    {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ (p.1 = 0 ∨ p.2 = 0)}.encard ≤ 5 := by
  have h2 : (X ^ 2 - C b : F[X]) ≠ 0 := Monic.ne_zero (by monicity!)
  have h3 : (X ^ 3 + C a * X + C b : F[X]) ≠ 0 := Monic.ne_zero (by monicity!)
  have d2 : (X ^ 2 - C b : F[X]).natDegree = 2 := by compute_degree!
  have d3 : (X ^ 3 + C a * X + C b : F[X]).natDegree = 3 := by compute_degree!
  have hsub : {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ (p.1 = 0 ∨ p.2 = 0)} ⊆
      (fun y => ((0 : F), y)) '' {y | (X ^ 2 - C b : F[X]).eval y = 0} ∪
        (fun x => (x, (0 : F))) '' {x | (X ^ 3 + C a * X + C b : F[X]).eval x = 0} := by
    rintro ⟨x, y⟩ ⟨he, hx | hy⟩
    · subst hx
      exact Or.inl ⟨y, by simp at he ⊢; linear_combination he, rfl⟩
    · subst hy
      exact Or.inr ⟨x, by simp at he ⊢; linear_combination -he, rfl⟩
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (2 : ℕ∞) + 3 := by
        gcongr
        · exact (Set.encard_image_le _ _).trans ((w124754 h2).trans (by rw [d2]; rfl))
        · exact (Set.encard_image_le _ _).trans ((w124754 h3).trans (by rw [d3]; rfl))
    _ = 5 := by norm_num

theorem w063827 (w580392 : w127424) {𝒟 : Set ℕ} {err : ℝ → ℝ → ℝ} (sum : w106776 𝒟 err) :
    ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C C' : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b c : F),
      finrank ℚ F = d → c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → N < (w967160 a b c).encard →
        ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤
          η * (ht c + max 0 (err C (Real.log |(discr F : ℝ)|))) + C' := by
  intro η hη
  obtain ⟨w151962, w436837, hH⟩ := w580392
  set η' := min η 1 / (4 * (w151962 + 1)) with w539508
  have w159613 : 0 < min η 1 := lt_min hη one_pos
  have w018422 : 0 < η' := div_pos w159613 (by positivity)
  have key : 4 * (w151962 + 1) * η' = min η 1 := by rw [w539508]; field_simp
  have w038255 : w151962 * η' ≤ 1 / 4 := by nlinarith [min_le_right η 1]
  have w342257 : w151962 * η' ≤ η / 4 := by nlinarith [min_le_left η 1]
  obtain ⟨N₀, hN₀⟩ := sum η' w018422
  refine ⟨N₀ + 5, fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hN₀ d hd
  refine ⟨C, w151962 * (3 + 2 * N₀), fun F _ _ a b c hd hc hdisc hN => ?_⟩
  set S := {p ∈ w967160 a b c | p.1 ≠ 0 ∧ p.2 ≠ 0}
  have hS : (N₀ : ℕ∞) < S.encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have hsub : w967160 a b c ⊆ S ∪
        {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ (p.1 = 0 ∨ p.2 = 0)} := by
      intro p hp
      by_cases h : p.1 ≠ 0 ∧ p.2 ≠ 0
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp.1, by tauto⟩
    have : (w967160 a b c).encard ≤ ((N₀ + 5 : ℕ) : ℕ∞) := by
      calc _ ≤ _ := Set.encard_le_encard hsub
        _ ≤ _ := Set.encard_union_le _ _
        _ ≤ (N₀ : ℕ∞) + 5 := add_le_add hle (w028217 a b)
        _ = _ := by push_cast; rfl
    exact absurd hN (not_lt.mpr this)
  have w901280 : S.Nonempty := Set.encard_pos.mp (zero_le.trans_lt hS)
  have w459568 : ∀ p ∈ S, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b := fun p hp => hp.1.1
  set W := (fun p : F × F => w557612 a b p.1) '' S
  have w703229 : BddBelow W := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩
    exact (hH F a b p.1 p.2 (w459568 p hp) hdisc).1⟩
  obtain ⟨_, ⟨P₀, hP₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (w901280.image _) (lt_add_one (sInf W))
  have hinf : ∀ p ∈ S, sInf W ≤ w557612 a b p.1 := fun p hp => csInf_le w703229 ⟨p, hp, rfl⟩
  set u := P₀.1 / P₀.2
  have hu : u ≠ 0 := div_ne_zero hP₀.2.1 hP₀.2.2
  obtain ⟨w004413, -, -, w121828, -⟩ := hH F a b P₀.1 P₀.2 (w459568 P₀ hP₀) hdisc
  have w331450 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) S := by
    rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨mul_left_cancel₀ (pow_ne_zero _ hu) h.1, mul_left_cancel₀ (pow_ne_zero _ hu) h.2⟩
  have hT : ∀ p ∈ (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) '' S,
      p.2 ^ 2 = p.1 ^ 3 + u ^ 4 * a * p.1 + u ^ 6 * b ∧ ∀ w : FinitePlace F, w 6 = 1 → w c = 1 →
        w (u ^ 4 * a) ≤ 1 → w (u ^ 6 * b) ≤ 1 → w (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) = 1 →
          w p.1 ≤ 1 := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, fun w hw hw' ha hb hD => hp.1.2 w u hw hw' ha hb (by rw [← w331450]; exact hD)⟩
    dsimp only
    linear_combination u ^ 6 * w459568 p hp
  obtain ⟨_, ⟨p, hp, rfl⟩, w876976⟩ := hC F (u ^ 4 * a) (u ^ 6 * b) c _ hd hc
    (by rw [w331450]; exact mul_ne_zero (pow_ne_zero _ hu) hdisc) hT (by rw [hinj.encard_image]; exact hS)
  have hinv := (hH F a b p.1 p.2 (w459568 p hp) hdisc).2.2.1 u hu
  have hm : sInf W ≤ η' * (ht (u ^ 4 * a) + ht (u ^ 6 * b) + ht c +
      max 0 (err C (Real.log |(discr F : ℝ)|))) + N₀ := by
    refine (hinf p hp).trans ?_
    rw [← hinv]
    exact w876976
  refine ⟨u, hu, ?_⟩
  have hK : 0 ≤ ht c + max 0 (err C (Real.log |(discr F : ℝ)|)) :=
    add_nonneg (div_nonneg (zero_le_logHeight₁ c) (Nat.cast_nonneg _)) (le_max_left _ _)
  have p1 := mul_le_mul_of_nonneg_left w121828 w018422.le
  have p2 := mul_le_mul_of_nonneg_right w038255 w004413
  have w864144 := mul_nonneg w018422.le hK
  have hN₀ : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have w152520 : w557612 a b P₀.1 ≤ 2 + 2 * N₀ +
      2 * (η' * (ht c + max 0 (err C (Real.log |(discr F : ℝ)|)))) := by
    nlinarith
  have w042049 := mul_le_mul_of_nonneg_left w152520 w436837
  have w182631 := mul_le_mul_of_nonneg_right w342257 hK
  have w705177 := mul_nonneg hη.le hK
  nlinarith

end w387988.Integral
