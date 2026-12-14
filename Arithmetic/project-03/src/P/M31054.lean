module
public import P.M89174

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w217716.w039529
open Polynomial

section w610532
variable {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (u : Fin n → K)

def w461190 : MvPolynomial (Fin n) L →+* IntermediateField.adjoin L (Set.range u) :=
  (MvPolynomial.aeval fun i => (⟨u i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
    IntermediateField.adjoin L (Set.range u))).toRingHom

theorem w461524 (P : MvPolynomial (Fin n) L) :
    (w461190 (L := L) u P : K) = MvPolynomial.aeval u P := by
  change (IntermediateField.adjoin L (Set.range u)).val (MvPolynomial.aeval _ P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

theorem w056828 (hu : AlgebraicIndependent L u) : Function.Injective (w461190 (L := L) u) :=
  fun P Q h => hu (by rw [← w461524, ← w461524, h])

theorem w625975 (x : K) (hx : x ∈ IntermediateField.adjoin L (Set.range u)) :
    ∃ P Q : MvPolynomial (Fin n) L, MvPolynomial.aeval u Q ≠ 0 ∧
      MvPolynomial.aeval u Q * x = MvPolynomial.aeval u P := by
  let S : IntermediateField L K :=
    { carrier := {x | ∃ P Q : MvPolynomial (Fin n) L, MvPolynomial.aeval u Q ≠ 0 ∧
        MvPolynomial.aeval u Q * x = MvPolynomial.aeval u P}
      mul_mem' := by
        rintro x y ⟨P₁, Q₁, h₁, e₁⟩ ⟨P₂, Q₂, h₂, e₂⟩
        refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
        rw [map_mul, map_mul, ← e₁, ← e₂]
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨P₁, Q₁, h₁, e₁⟩ ⟨P₂, Q₂, h₂, e₂⟩
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp⟩
      inv_mem' := by
        rintro x ⟨P, Q, h, e⟩
        by_cases hx : x = 0
        · exact ⟨0, 1, by simp, by simp [hx]⟩
        refine ⟨Q, P, ?_, ?_⟩
        · rw [← e]
          exact mul_ne_zero h hx
        · rw [← e]
          field_simp }
  have hle : IntermediateField.adjoin L (Set.range u) ≤ S :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩)
  exact hle hx

theorem w387302 (s : Finset (IntermediateField.adjoin L (Set.range u))) :
    ∃ Q : MvPolynomial (Fin n) L, w461190 (L := L) u Q ≠ 0 ∧
      ∀ e ∈ s, w461190 (L := L) u Q * e ∈ Set.range (w461190 (L := L) u) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert e s he ih =>
    obtain ⟨Q, hQ, hs⟩ := ih
    obtain ⟨P₁, Q₁, hQ₁, e₁⟩ := w625975 u (e : K) e.2
    have w444720 : w461190 (L := L) u Q₁ ≠ 0 := by
      intro h
      apply hQ₁
      rw [← w461524, h]
      rfl
    have e₁' : w461190 (L := L) u Q₁ * e = w461190 (L := L) u P₁ := by
      apply Subtype.ext
      rw [IntermediateField.coe_mul, w461524, w461524, e₁]
    refine ⟨Q * Q₁, by rw [map_mul]; exact mul_ne_zero hQ w444720, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨Q * P₁, by rw [map_mul, map_mul, mul_assoc, e₁']⟩
    · obtain ⟨P, hP⟩ := hs x hx
      exact ⟨P * Q₁, by rw [map_mul, map_mul, hP]; ring⟩

end w610532

theorem w477814 : w069399 := by
  intro L K _ _ _ _ n u hu hfin
  classical
  set E := IntermediateField.adjoin L (Set.range u) with hE
  set ψ := w461190 (L := L) u with w988442
  have hψ := w056828 u hu
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  obtain ⟨w930615, hθ₀⟩ := Field.exists_primitive_element E K
  have w170205 : IsIntegral E w930615 := .of_finite E w930615
  set g := minpoly E w930615 with hg
  have hgm : g.Monic := minpoly.monic w170205
  obtain ⟨Q, hQ, hQs⟩ := w387302 u g.coeffs
  set c := ψ Q with hc
  set θ : K := algebraMap E K c * w930615 with hθ
  set w864189 := g.scaleRoots c with hfE
  have w433736 : w864189.Monic := (monic_scaleRoots_iff c).2 hgm
  have w149738 : aeval θ w864189 = 0 := scaleRoots_aeval_eq_zero (minpoly.aeval E w930615)
  have w943370 : ∀ i, w864189.coeff i ∈ Set.range ψ := by
    intro i
    rw [hfE, coeff_scaleRoots]
    by_cases hi : g.coeff i = 0
    · exact ⟨0, by simp [hi]⟩
    rcases Nat.lt_or_ge i g.natDegree with hlt | w112245
    · obtain ⟨P, hP⟩ := hQs _ (coeff_mem_coeffs hi)
      obtain ⟨k, hk⟩ : ∃ k, g.natDegree - i = k + 1 := ⟨g.natDegree - i - 1, by omega⟩
      refine ⟨P * Q ^ k, ?_⟩
      rw [map_mul, map_pow, hP, ← hc, hk, pow_succ]
      ring
    · have hdi : i = g.natDegree := le_antisymm (le_natDegree_of_ne_zero hi) w112245
      refine ⟨1, ?_⟩
      rw [map_one, hdi, Nat.sub_self, pow_zero, mul_one, hgm.coeff_natDegree]
  obtain ⟨f, hf⟩ := (mem_lifts w864189).1 ((lifts_iff_coeff_lifts w864189).2 w943370)
  have hfm : f.Monic := monic_of_injective hψ (hf ▸ w433736)
  have hc0 : algebraMap E K c ≠ 0 := (map_ne_zero_iff _ (algebraMap E K).injective).2 hQ
  have w408774 : IntermediateField.adjoin E {θ} = ⊤ := by
    rw [eq_top_iff, ← hθ₀, IntermediateField.adjoin_simple_le_iff]
    have h : w930615 = algebraMap E K c⁻¹ * θ := by
      rw [hθ, map_inv₀, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    rw [h]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self E θ)
  have w188311 : IsIntegral E θ := .of_finite E θ
  have w159613 : minpoly E θ = w864189 := by
    obtain ⟨r, hr⟩ := minpoly.dvd E θ w149738
    have hmm := minpoly.monic w188311
    have hrm : r.Monic := hmm.of_mul_monic_left (hr ▸ w433736)
    have w795580 : (minpoly E θ).natDegree = w864189.natDegree := by
      rw [hfE, natDegree_scaleRoots, ← IntermediateField.adjoin.finrank w188311,
        ← IntermediateField.adjoin.finrank w170205, w408774, hθ₀]
    have hr0 : r.natDegree = 0 := by
      have h := congrArg natDegree hr
      rw [hmm.natDegree_mul hrm] at h
      omega
    rw [hr, eq_one_of_monic_natDegree_zero hrm hr0, mul_one]
  have hsep : w864189.Separable := w159613 ▸ Algebra.IsSeparable.isSeparable E θ
  obtain ⟨a, b, hab⟩ := hsep
  obtain ⟨D, hD, hDs⟩ := w387302 u (a.coeffs ∪ b.coeffs)
  have hlift : ∀ p : E[X], (∀ x ∈ p.coeffs, ψ D * x ∈ Set.range ψ) →
      ∃ P : (MvPolynomial (Fin n) L)[X], P.map ψ = C (ψ D) * p := by
    intro p hp
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ?_)
    rw [coeff_C_mul]
    by_cases hi : p.coeff i = 0
    · exact ⟨0, by simp [hi]⟩
    · exact hp _ (coeff_mem_coeffs hi)
  obtain ⟨A, hA⟩ := hlift a fun x hx => hDs x (Finset.mem_union_left _ hx)
  obtain ⟨B, hB⟩ := hlift b fun x hx => hDs x (Finset.mem_union_right _ hx)
  have hcomp : (algebraMap E K).comp ψ = (MvPolynomial.aeval u).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · simp [w988442, w461190]
    · simp [w988442, w461190]
  refine ⟨θ, f, A, B, D, ?_, hfm, ?_, ?_, ?_⟩
  · rw [← IntermediateField.adjoin_adjoin_left, w408774, IntermediateField.restrictScalars_top]
  · rw [← hcomp, ← eval₂_map, hf, ← aeval_def]
    exact w149738
  · apply map_injective ψ hψ
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, hA, hB, hf,
      Polynomial.map_C, mul_assoc, mul_assoc, ← mul_add, hab, mul_one]
  · rintro rfl
    exact hD (map_zero ψ)

end w439130.w611278.w681870.w217716.w039529
