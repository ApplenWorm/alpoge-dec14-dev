import P.M09808
import P.M50120
import P.M47603

namespace w439130.w902588.Pair

open Module IntermediateField

theorem w812594 : w196717 := by
  intro hL k F _ _ _ _ E U hU w795580 h2
  by_contra w713276
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u₀, w048745, w407711⟩ : ∃ u ∈ U, u ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun h => by
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨u₁, w467715, hu₁⟩ : ∃ u₁ ∈ U, u₁ ∉ Submodule.span k {u₀} := by
    by_contra h
    push Not at h
    have hle := Submodule.finrank_mono (show U ≤ Submodule.span k {u₀} from h)
    rw [finrank_span_singleton w407711] at hle
    omega
  have w013210 : ∀ u ∈ U, u / u₀ ∈ adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} :=
    fun u hu => subset_adjoin _ _ ⟨u, hu, u₀, w048745, rfl⟩
  have hbot : adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} ≠ ⊥ := by
    intro hb
    have h1 := w013210 u₁ w467715
    rw [hb, mem_bot] at h1
    obtain ⟨c, hc⟩ := h1
    apply hu₁
    have hu : u₁ = c • u₀ := by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ w407711]
    rw [hu]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₀)
  set F₀ := adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} with hF₀
  obtain ⟨w539097, hfin⟩ := hL.w603287 k F F₀ hbot
  have he : 2 ≤ finrank F₀ F := by
    have h1 : 0 < finrank F₀ F := Module.finrank_pos
    have w860464 : finrank F₀ F ≠ 1 := fun h => w713276 (finrank_eq_one_iff_eq_top.mp h)
    omega
  set D : v211053 k F := E + v964276 k u₀ with hD
  have w655617 : ∀ Q, D Q = E Q + Q.v121985 u₀ := fun Q => by
    rw [hD, Finsupp.add_apply, v432712 hL.w907986 w407711]
  have w525367 : ∀ u ∈ U, u ≠ 0 → ∀ Q : w877358 k F, -E Q ≤ Q.v121985 u := fun u hu hu0 Q =>
    (Q.w428718 hu0).mp ((hL.w335429 k F E u).mp (hU hu) Q)
  have w830977 : ∀ Q, 0 ≤ D Q := fun Q => by
    rw [w655617]
    have := w525367 u₀ w048745 w407711 Q
    omega
  have w797783 : D.v957260 = E.v957260 := by rw [hD, v211053.w763942, hL.w962636 k F u₀ w407711, add_zero]
  have hinj : Function.Injective (LinearMap.mulRight k u₀⁻¹ : F →ₗ[k] F) :=
    mul_left_injective₀ (inv_ne_zero w407711)
  set V := U.map (LinearMap.mulRight k u₀⁻¹) with hV
  have w910138 : finrank k V = finrank k U :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U)).symm
  have w403742 : ∀ v ∈ V, v ∈ F₀ := by
    rintro v ⟨u, hu, rfl⟩
    simpa [div_eq_mul_inv] using w013210 u hu
  have w415589 : V ≤ w169090 k D := by
    rintro v ⟨u, hu, rfl⟩
    rw [hL.w335429 k F]
    intro Q
    by_cases hu0 : u = 0
    · simp only [hu0, LinearMap.mulRight_apply, zero_mul]
      exact Or.inl rfl
    refine Or.inr ?_
    change -(D Q) ≤ Q.v121985 (u * u₀⁻¹)
    rw [hL.w633397 k F Q _ _ hu0 (inv_ne_zero w407711), Q.w926864 hL.w633397 w407711, w655617]
    have := w525367 u hu hu0 Q
    omega
  obtain ⟨E₀, w189216, w351917, w321647⟩ := w112967.w171239 F₀ hL D w830977
  have w601425 := w112967.w506961 F₀ hL D E₀ w351917 V w403742 w415589
  have hdim := hL.w470990 k F₀ E₀ w189216
  have w462631 : (2 : ℤ) * E₀.v957260 ≤ finrank F₀ F * E₀.v957260 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) w189216
  rw [w910138] at w601425
  have w200317 : (finrank k U : ℤ) ≤ finrank k (w169090 k E₀) := by exact_mod_cast w601425
  omega

end w439130.w902588.Pair
