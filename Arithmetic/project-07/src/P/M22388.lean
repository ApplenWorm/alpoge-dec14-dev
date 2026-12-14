module
public import P.M06402
public import P.M94702

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem w097663 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < w698702 v x) : v.valuation F x < 1 := by
  unfold w698702 at h
  by_cases hx : v.valuation F x = 0
  · rw [hx]
    exact zero_lt_one
  · have h' : WithZero.log (v.valuation F x) < 0 := by omega
    simpa using (WithZero.log_lt_iff_lt_exp hx).1 h'

private theorem w569711 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < -w698702 v x) : 1 < v.valuation F x := by
  unfold w698702 at h
  have hx : v.valuation F x ≠ 0 := by
    intro hx
    rw [hx, WithZero.log_zero] at h
    simp at h
  have h' : (0 : ℤ) < WithZero.log (v.valuation F x) := by omega
  simpa using (WithZero.lt_log_iff_exp_lt hx).1 h'

private theorem w747972 (v : HeightOneSpectrum (𝓞 F)) (x : F) : w698702 v x⁻¹ = -w698702 v x := by
  unfold w698702
  rw [map_inv₀, WithZero.log_inv]

private theorem w294002 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : w698702 v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F (n : 𝓞 F)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) v).2 h
  rw [map_natCast] at h1
  unfold w698702
  rw [h1]
  simp

private theorem w521042 {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : 0 < -w698702 v j) : w698702 v (j - 1728) = w698702 v j := by
  have hj := w569711 h
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    calc v.valuation F (1728 : F) = v.valuation F (algebraMap (𝓞 F) F 1728) := by
          rw [map_ofNat (algebraMap (𝓞 F) F)]
      _ ≤ 1 := HeightOneSpectrum.valuation_le_one (K := F) v (1728 : 𝓞 F)
  unfold w698702
  rw [Valuation.map_sub_eq_of_lt_left _ (h1728.trans_lt hj)]

private theorem w284179 (j : F) :
    {v : HeightOneSpectrum (𝓞 F) |
      0 < -w698702 v j ∨ 0 < w698702 v j ∨ 0 < w698702 v (j - 1728)}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) j).union
    ((HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹))).subset ?_
  rintro v (h | h | h)
  · exact Or.inl (w569711 h)
  · refine Or.inr (Or.inl (w569711 ?_))
    rw [w747972]
    omega
  · refine Or.inr (Or.inr (w569711 ?_))
    rw [w747972]
    omega

theorem w156318 (j : F) (p M : ℕ) :
    w235342 (w967502 (6 * p) j) + w235342 (w321388 (6 * p) M j) ≤
      w627568 M p j := by
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | w698702 v (6 * p : F) = 0 ∧
      ((0 < -w698702 v j ∧ -w698702 v j < M) ∨ (0 < w698702 v j ∧ ¬ (3 : ℤ) ∣ w698702 v j) ∨
        (0 < w698702 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ w698702 v (j - 1728)))} with hS
  have hcast : ((6 * p : ℕ) : F) = 6 * p := by push_cast; ring
  have hfin : S.Finite := (w284179 j).subset (by
    rintro v ⟨-, (h | h | h)⟩
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1))
  have hA : w967502 (6 * p) j ⊆ S := by
    rintro v ⟨w573381, h⟩
    refine ⟨by rw [← hcast]; exact w294002 w573381, ?_⟩
    rcases h with h | h | h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hB : w321388 (6 * p) M j ⊆ S := by
    rintro v ⟨w573381, h₁, h₂⟩
    exact ⟨by rw [← hcast]; exact w294002 w573381, Or.inl ⟨h₁, h₂⟩⟩
  have hdisj : Disjoint (w967502 (6 * p) j) (w321388 (6 * p) M j) := by
    rw [Set.disjoint_left]
    rintro v ⟨-, h⟩ ⟨-, w937357, -⟩
    have hsub := w521042 w937357
    omega
  have hAB : w967502 (6 * p) j ∪ w321388 (6 * p) M j ⊆ S := Set.union_subset hA hB
  have key : (∑ᶠ v ∈ w967502 (6 * p) j, log (Ideal.absNorm v.asIdeal : ℝ)) +
      ∑ᶠ v ∈ w321388 (6 * p) M j, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_mem_union hdisj (hfin.subset hA) (hfin.subset hB), ← Set.union_sdiff_cancel hAB,
      finsum_mem_union Set.disjoint_sdiff_right ((hfin.subset hA).union (hfin.subset hB))
        hfin.sdiff]
    exact le_add_of_nonneg_right
      (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ Real.log_natCast_nonneg _)
  unfold w235342 w627568
  rw [← add_div]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end w387988
