module
public import P.M22726
public import P.M69502
public import P.M98190
public import P.M14006

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w064250 w328444

theorem w066736 : w064250 := by
  intro w421624 A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω w005232 hsize F E _ _ _ _ _ _ _ _ σ hσ hcard w795580 z P hP w365465
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have := hP.v754373 hρ i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.v283658
  have w884877 : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : w728480 ω.Λ z := ⟨o, hΛ, w884877⟩
  set c := w550701 σ with w839225
  have hc0 : ∀ s, c s ≠ 0 := fun s => Finsupp.mem_support_iff.1 (Finset.mem_filter.1 s.2.2).1
  have hc1 : ∀ s, c s ≠ 1 := fun s => (Finset.mem_filter.1 s.2.2).2
  set ω' := v243971 (w911782 (v115311 σ) ω) (v220501 k σ) with w399353
  have hY : ∀ i, aeval (w335257 z c) (Sum.elim (eqns ρ) (v220501 k σ) i) = 0 := by
    rintro (i | p)
    · exact w853876 hρ hz hc0 hc1 i
    · simp only [Sum.elim_inr]
      rw [w841293]
      have h := (hP.w660725 hσ).1 w365465 p.2
      rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at h
      rw [(map_eq_zero_iff _ (algebraMap F E).injective).1 h, mul_zero]
  have w980250 : w728480 ω'.Λ (w335257 z c) := w711848 hint c
  by_cases hs : ω'.w733592 fun j => algebraMap F (AlgebraicClosure F) (w335257 z c j)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz i)
    obtain ⟨P', hP'⟩ : ∃ P' : G.v294081 (AlgebraicClosure F), P'.v753664 z' :=
      w473788.v294081.w345183 (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 w884877⟩
    obtain ⟨H', w598116, w318498⟩ := w349858 w421624 hρ G hω hσ hP' hs
    let f : AlgebraicClosure F →ₐ[F] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E)
    let w331580 : AlgebraicClosure F →ₐ[k] E := f.restrictScalars k
    have hPf : G.map hρ w331580 P' = P := by
      refine w473788.v294081.v753664.ext (G.w508735 hρ w331580 hP') ?_
      convert hP using 2 with l
      simp [w331580, f, z']
    refine ⟨H'.map (G.map hρ w331580), ?_, fun b hb => ?_⟩
    · haveI := w598116
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.v439727 hρ w331580))
        (AddSubgroup.equivMapOfInjective H' _ (G.v439727 hρ w331580)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      have hQ := w473788.v294081.w627354 (P' + b')
      refine ((G.w508735 hρ w331580 hQ).w660725 hσ).2 fun i => ?_
      have h0 := (hQ.w660725 hσ).1 (w318498 b' hb') i
      have := congrArg f h0
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      exact this
  · right
    have h1 := hoff (w738265 g) k θ _ _ (Sum.elim (eqns ρ) (v220501 k σ))
      (w274464 (w993836 hρ) (w352621 hσ)) ω'
      (w358337 _ (w411672 hω)) (w940856 _ (w087225 w005232))
      (w044532 hsize hcard w795580) F (w335257 z c) hY w980250 hs
    have h2 := w204580 z c
    have h3 := w539552 ω ω' rfl z c hc0 hc1
    set d := finrank ℚ F
    set fs := w738265 g
    set L := 1 + Real.log |(discr F : ℝ)|
    set H := ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)
    have hsum : ∑ s, (3 * logHeight₁ (c s) + (d : ℝ) * Real.log 2) =
        3 * ∑ s, logHeight₁ (c s) + (Fintype.card (v115311 σ) : ℝ) * (d * Real.log 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : ∑ s, logHeight₁ (c s) ≤ H := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Finset.sum_coe_sort _ (fun α => logHeight₁ ((σ i).coeff α))).le.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_logHeight₁ _
    have hHs : 0 ≤ ∑ s, logHeight₁ (c s) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have h5 : (Fintype.card (v115311 σ) : ℝ) ≤ fs := by exact_mod_cast w689006 hcard hsize.2.2.2.1 w795580
    have w810971 : 0 ≤ ω.w166049 z := finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
    have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have w667311 : Real.log 2 ≤ L := by have := Real.log_two_lt_d9; linarith
    have ha : (0 : ℝ) ≤ A fs := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ B fs d := Nat.cast_nonneg _
    have e1 : (Fintype.card (v115311 σ) : ℝ) * (d * Real.log 2) ≤ fs * d * L := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have w308160 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      rw [mul_assoc]
      exact mul_le_mul h5 (mul_le_mul_of_nonneg_left w667311 hd) (mul_nonneg hd w308160) (Nat.cast_nonneg _)
    have e2 := mul_le_mul_of_nonneg_left h3 ha
    have w694113 := mul_le_mul_of_nonneg_left e1 ha
    have w033666 := mul_le_mul_of_nonneg_left h4 ha
    have w574061 := mul_nonneg ha w810971
    show logHeight z ≤ ((3 * A fs : ℕ) : ℝ) * (ω.w166049 z + H) + ((B fs d + A fs * fs * d : ℕ) : ℝ) * L
    push_cast
    rw [hsum] at e2
    linear_combination h2 + h1 + e2 + w694113 + 3 * w033666 + 2 * w574061

end w387988.w430892
