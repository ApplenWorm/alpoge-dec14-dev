module
public import P.M77287

@[expose] public section

namespace w387988

open w351061 NumberField IsDedekindDomain Module Real WithZeroMulInt Height

variable {F : Type} [Field F] [NumberField F]

private lemma w678115 {v : HeightOneSpectrum (𝓞 F)} {z : F}
    (h : 1 < v.valuation F z) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ log⁺ (FinitePlace.mk v z) := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have h0 : v.valuation F z ≠ 0 := (zero_lt_one.trans h).ne'
  have w107972 : FinitePlace.mk v z =
      ((Ideal.absNorm v.asIdeal : NNReal) ^ (WithZero.unzero h0).toAdd : NNReal) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', toNNReal_neg_apply _ h0]
  have w578897 : 1 < (Ideal.absNorm v.asIdeal : NNReal) ^ (WithZero.unzero h0).toAdd := by
    have := toNNReal_strictMono hN h
    rwa [map_one, toNNReal_neg_apply _ h0] at this
  have hk : 1 ≤ (WithZero.unzero h0).toAdd := (one_lt_zpow_iff_right₀ hN).1 w578897
  have hle : (Ideal.absNorm v.asIdeal : NNReal) ≤
      (Ideal.absNorm v.asIdeal : NNReal) ^ (WithZero.unzero h0).toAdd := by
    simpa using zpow_le_zpow_right₀ hN.le hk
  have hle' : (Ideal.absNorm v.asIdeal : ℝ) ≤ FinitePlace.mk v z := by
    rw [w107972]; exact_mod_cast hle
  have hpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
    have : (1 : ℝ) < Ideal.absNorm v.asIdeal := by exact_mod_cast hN
    linarith
  exact (log_le_log hpos hle').trans (le_max_right _ _)

private lemma w709980 (z : F) :
    ∑ᶠ w : FinitePlace F, log⁺ (w z) ≤ logHeight₁ z := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v z) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  linarith

private lemma w167424 {z : F} (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, log⁺ (FinitePlace.mk v z) ≤ logHeight₁ z := by
  classical
  refine le_trans ?_ (w709980 z)
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  have hsupp : (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      log⁺ (FinitePlace.equivHeightOneSpectrum.symm v z)) ⊆
        ↑(S ∪ (HeightOneSpectrum.Support.finite (𝓞 F) z).toFinset) := by
    intro v w573381
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    by_contra w483633
    apply w573381
    have hle : v.valuation F z ≤ 1 := not_lt.1 w483633
    have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal :=
      NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
    have h1 : toNNReal hN.ne_zero (v.valuation F z) ≤ 1 := (toNNReal_le_one_iff hN).2 hle
    rw [posLog_eq_zero_iff]
    change |FinitePlace.mk v z| ≤ 1
    rw [FinitePlace.mk_apply, abs_norm, FinitePlace.norm_embedding']
    exact_mod_cast h1
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ ↦ posLog_nonneg)

private noncomputable def w314149 (z : F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  ((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).toFinset

private lemma w444816 {z : F} {v : HeightOneSpectrum (𝓞 F)} (hz : z ≠ 0)
    (w573381 : v.valuation F z ≠ 1) : v ∈ w314149 z := by
  simp only [w314149, Set.Finite.mem_toFinset, Set.mem_union]
  rcases w573381.lt_or_gt with h | h
  · right
    change 1 < v.valuation F z⁻¹
    rw [map_inv₀]
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hz) |>.2 h
  · left
    exact h

private lemma w245201 (z : F) :
    ∑ v ∈ w314149 z, log (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * logHeight₁ z := by
  have hloc : ∀ v ∈ w314149 z, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      log⁺ (FinitePlace.mk v z) + log⁺ (FinitePlace.mk v z⁻¹) := by
    intro v w573381
    simp only [w314149, Set.Finite.mem_toFinset, Set.mem_union] at w573381
    rcases w573381 with h | h
    · exact (w678115 h).trans (le_add_of_nonneg_right posLog_nonneg)
    · exact (w678115 h).trans (le_add_of_nonneg_left posLog_nonneg)
  calc ∑ v ∈ w314149 z, log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ ∑ v ∈ w314149 z, (log⁺ (FinitePlace.mk v z) + log⁺ (FinitePlace.mk v z⁻¹)) :=
        Finset.sum_le_sum hloc
    _ = ∑ v ∈ w314149 z, log⁺ (FinitePlace.mk v z) +
          ∑ v ∈ w314149 z, log⁺ (FinitePlace.mk v z⁻¹) := Finset.sum_add_distrib
    _ ≤ logHeight₁ z + logHeight₁ z⁻¹ :=
        add_le_add (w167424 _) (w167424 _)
    _ = 2 * logHeight₁ z := by rw [logHeight₁_inv]; ring

private lemma w434228 {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
    linarith

theorem w363945 : w229430 := by
  intro F _ _ s x hs _ _ hcover
  classical
  have w463900 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := by
    intro v
    apply log_nonneg
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have hsub : (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      ∑ᶠ (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        log (Ideal.absNorm v.asIdeal : ℝ)) ⊆ ↑(s.biUnion w314149) := by
    intro v w573381
    by_contra hvU
    apply w573381
    have hP : ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := by
      intro hP
      obtain ⟨z, hz, w483633⟩ := hcover v hP
      exact hvU (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨z, hz, w444816 (hs z hz) w483633⟩))
    beta_reduce
    rw [finsum_eq_if]
    exact ite_eq_right_iff.2 fun h ↦ absurd h hP
  have h1 : (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1), log (Ideal.absNorm v.asIdeal : ℝ))
        ≤ ∑ v ∈ s.biUnion w314149, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [finsum_eq_sum_of_support_subset _ hsub]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    · exact le_rfl
    · exact w463900 v
  have h2 := w434228 s w314149 w463900
  have h3 : ∑ z ∈ s, ∑ v ∈ w314149 z, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ z ∈ s, 2 * logHeight₁ z := Finset.sum_le_sum fun z _ ↦ w245201 z
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have w774704 : ∑ z ∈ s, ht z = (∑ z ∈ s, logHeight₁ z) / finrank ℚ F := by
    simp only [ht, Finset.sum_div]
  rw [w647290, w774704, div_le_iff₀ hd, mul_assoc, div_mul_cancel₀ _ hd.ne', Finset.mul_sum]
  exact h1.trans (h2.trans h3)

end w387988
