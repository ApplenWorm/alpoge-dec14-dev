module
public import P.M06402
public import P.M94702

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem w418541 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ∃ a : ℤ, v.valuation F x = WithZero.exp a ∧ w698702 v x = -a :=
  ⟨WithZero.log (v.valuation F x), (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm, rfl⟩

private theorem w109389 (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | w698702 v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset fun v w573381 => ?_
  obtain ⟨a, ha, ho⟩ := w418541 v hx
  have ha0 : a ≠ 0 := by
    rw [Set.mem_ofPred_eq, ho] at w573381
    omega
  rcases lt_or_gt_of_ne ha0 with h | h
  · refine Or.inr (show 1 < v.valuation F x⁻¹ from ?_)
    rw [map_inv₀, ha, ← WithZero.exp_neg, WithZero.one_lt_exp_iff]
    omega
  · refine Or.inl (show 1 < v.valuation F x from ?_)
    rw [ha, WithZero.one_lt_exp_iff]
    exact h

private theorem w830758 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    0 ≤ w698702 v x ↔ v.valuation F x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  obtain ⟨a, ha, ho⟩ := w418541 v hx
  rw [ho, ha, WithZero.exp_le_one_iff]
  omega

private theorem w558018 (v : HeightOneSpectrum (𝓞 F)) {j : F}
    (h : 0 < w698702 v (j - 1728)) : 0 ≤ w698702 v j := by
  rw [w830758]
  have h1 := (w830758 v (j - 1728)).1 h.le
  have h2 : v.valuation F (algebraMap (𝓞 F) F 1728) ≤ 1 := v.valuation_le_one _
  rw [map_ofNat] at h2
  calc v.valuation F j = v.valuation F ((j - 1728) + 1728) := by rw [sub_add_cancel]
    _ ≤ max (v.valuation F (j - 1728)) (v.valuation F 1728) := Valuation.map_add _ _ _
    _ ≤ 1 := max_le h1 h2

private theorem w294002 (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : w698702 v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F n) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact h
  rw [map_natCast] at h1
  simp [w698702, h1]

private theorem w898054 {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : w475894 v j) : w698702 v j ≠ 0 ∨ w698702 v (j - 1728) ≠ 0 := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h.ne
  · exact Or.inl h.ne'
  · exact Or.inr h.ne'

private theorem w340914 {α : Type*} {s t : Set α} (g : α → ℝ) (hg : ∀ v, 0 ≤ g v)
    (ht : t.Finite) (hst : s ⊆ t) :
    ∑ᶠ v ∈ s, g v ≤ ∑ᶠ v ∈ t, g v := by
  rw [← Set.union_sdiff_cancel hst, finsum_mem_union Set.disjoint_sdiff_right (ht.subset hst)
    (ht.subset Set.sdiff_subset)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ => hg v)

theorem w298267 (j₁ j₂ : F) (p M : ℕ) (hM : 1 ≤ M) :
    w235342 (w967502 (6 * p) j₁) + w235342 (w321388 (6 * p) M j₁) ≤
      w496085 M p j₁ j₂ +
        w235342 {v : HeightOneSpectrum (𝓞 F) | w698702 v j₂ ≤ -(M : ℤ)} := by
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hg : ∀ v, 0 ≤ g v := fun v => log_natCast_nonneg _
  set A := w967502 (6 * p) j₁
  set B := w321388 (6 * p) M j₁
  set S₁ : Set (HeightOneSpectrum (𝓞 F)) := {v | w698702 v (6 * p : F) = 0 ∧
    -(M : ℤ) < w698702 v j₁ ∧ -(M : ℤ) < w698702 v j₂ ∧ (w475894 v j₁ ∨ w475894 v j₂)}
  set S₂ : Set (HeightOneSpectrum (𝓞 F)) := {v | w698702 v j₂ ≤ -(M : ℤ)} with w801810
  have hS₂ : S₂.Finite := (w109389 j₂).subset fun v w573381 => by
    simp only [w801810, Set.mem_ofPred_eq] at w573381 ⊢
    omega
  have hS₁ : S₁.Finite := by
    refine (((w109389 j₁).union (w109389 (j₁ - 1728))).union
      ((w109389 j₂).union (w109389 (j₂ - 1728)))).subset fun v w573381 => ?_
    rcases w573381.2.2.2 with h | h
    · exact Or.inl (w898054 h)
    · exact Or.inr (w898054 h)
  have hprime : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      w698702 v (6 * p : F) = 0 := fun v h => by
    have h1 := w294002 v h
    push_cast at h1
    exact h1
  have hsplit : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      -(M : ℤ) < w698702 v j₁ → w475894 v j₁ → v ∈ S₁ ∪ S₂ := fun v hn hlt w217862 => by
    by_cases h₂ : -(M : ℤ) < w698702 v j₂
    · exact Or.inl ⟨hprime v hn, hlt, h₂, Or.inl w217862⟩
    · exact Or.inr (show w698702 v j₂ ≤ -(M : ℤ) by omega)
  have w027192 : ∀ v ∈ A, 0 ≤ w698702 v j₁ := fun v w573381 => by
    rcases w573381.2 with h | h | h
    · omega
    · omega
    · exact w558018 v (by omega)
  have hsub : A ∪ B ⊆ S₁ ∪ S₂ := by
    rintro v (w573381 | w573381)
    · refine hsplit v w573381.1 (by have := w027192 v w573381; omega) ?_
      rcases w573381.2 with h | h | h
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [h]; decide⟩)
    · obtain ⟨hn, h0, hlt⟩ := w573381
      exact hsplit v hn (by omega) (Or.inl (by omega))
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro v w057364 w847921
    have := w027192 v w057364
    have := w847921.2.1
    omega
  have hfin : (S₁ ∪ S₂).Finite := hS₁.union hS₂
  have hA : A.Finite := hfin.subset (Set.subset_union_left.trans hsub)
  have hB : B.Finite := hfin.subset (Set.subset_union_right.trans hsub)
  unfold w235342 w496085
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change (∑ᶠ v ∈ A, g v) + ∑ᶠ v ∈ B, g v ≤ (∑ᶠ v ∈ S₁, g v) + ∑ᶠ v ∈ S₂, g v
  rw [← finsum_mem_union hdisj hA hB, ← finsum_mem_union_inter hS₁ hS₂]
  refine (w340914 g hg hfin hsub).trans (le_add_of_nonneg_right ?_)
  exact finsum_nonneg fun v => finsum_nonneg fun _ => hg v

theorem w200393 (M p : ℕ) (j₁ j₂ : F) :
    w496085 M p j₁ j₂ = w496085 M p j₂ j₁ := by
  unfold w496085
  congr 1
  refine finsum_congr fun v => ?_
  have h : (w698702 v (6 * p : F) = 0 ∧ -(M : ℤ) < w698702 v j₁ ∧ -(M : ℤ) < w698702 v j₂ ∧
      (w475894 v j₁ ∨ w475894 v j₂)) ↔ (w698702 v (6 * p : F) = 0 ∧
      -(M : ℤ) < w698702 v j₂ ∧ -(M : ℤ) < w698702 v j₁ ∧ (w475894 v j₂ ∨ w475894 v j₁)) := by
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨a, c, b, d.symm⟩
  rw [h]

end w387988
