import P.M79335

noncomputable section
namespace w439130.v274497
open NumberField Module IsDedekindDomain
open w351061 (w647290)

variable {F : Type} [Field F] [NumberField F]

private theorem w804644 (P : FinitePlace F) (x : F) :
    P x = 1 ↔ P.maximalIdeal.valuation F x = 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (NumberField.HeightOneSpectrum.absNorm_ne_zero _)
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _).ne'

private theorem w308075 (P : FinitePlace F) (x₀ : F) :
    ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1) ↔
      (P.maximalIdeal.valuation F x₀ ≠ 1 ∨ P.maximalIdeal.valuation F (x₀ - 1) ≠ 1) := by
  rw [w804644, w804644, Valuation.map_sub_swap]
  tauto

private theorem w474256 {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}.Finite := by
  have h1 : (1 - x₀) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hfin := (FinitePlace.hasFiniteMulSupport hx0).union (FinitePlace.hasFiniteMulSupport h1)
  refine (hfin.preimage (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)).subset fun v w573381 => ?_
  have := (w308075 (FinitePlace.mk v) x₀).2 (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [Set.mem_preimage, Set.mem_union, Function.mem_mulSupport]
  tauto

private theorem w395188 {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (T : Finset (FinitePlace F)) :
    ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
      Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * w647290 x₀ := by
  classical
  have hS := w474256 hx0 hx1
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  have e : (finrank ℚ F : ℝ) * w647290 x₀ = ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [w351061.w647290, mul_div_cancel₀ _ hd]
    rfl
  rw [e, finsum_mem_eq_finite_toFinset_sum _ hS]
  calc _ = ∑ v ∈ (T.filter fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)).image FinitePlace.maximalIdeal,
        Real.log (Ideal.absNorm v.asIdeal) :=
        (Finset.sum_image fun a _ b _ h => FinitePlace.maximalIdeal_injective h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v w573381 => ?_) fun v _ _ => Real.log_natCast_nonneg _
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 w573381
  rw [Set.Finite.mem_toFinset]
  exact (w308075 P x₀).1 (Finset.mem_filter.1 hP).2

theorem w786555 : w066595 := by
  intro hR k F _ _ _ _ _ d x₀ e s hx0 hx1 he
  classical
  set T := s.filter (fun P => P (d.factorial : F) = 1)
  have hT : ∀ P ∈ T, P (d.factorial : F) = 1 := fun P hP => (Finset.mem_filter.1 hP).2
  clear_value T
  have h1 := hR k F T e fun P _ => he P
  have h2 := w395188 hx0 hx1 T
  have h3 : ∑ P ∈ T, w758209 d x₀ e P = ∑ P ∈ T, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) +
      ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
        Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hP => ?_
    unfold w758209
    split_ifs with hd hc <;> first | exact absurd (hT P hP) hd | ring
  rw [h3]
  linarith

end w439130.v274497
