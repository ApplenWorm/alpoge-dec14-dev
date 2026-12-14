import Mathlib
set_option autoImplicit false

namespace w341306.w348766
open Polynomial IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
theorem tow (N : IntermediateField K Ω) : IsScalarTower k N Ω := .of_algebraMap_eq fun _ => rfl
theorem v418731 [CharZero k] (N : IntermediateField K Ω) {y : Ω} (h : y ∈ adjoin N {c : Ω | IsAlgebraic k c}) : ∃ (θ : Ω) (P : N[X]), IsIntegral k θ ∧ aeval θ P = y := by
  have := tow (k := k) N
  obtain ⟨T, s, m⟩ := exists_finset_of_mem_adjoin h
  have := finiteDimensional_adjoin (K := k) (S := (T : Set Ω)) fun x q => (s q).isIntegral
  obtain ⟨α, e⟩ := Field.exists_primitive_element k (adjoin k (T : Set Ω))
  have i : IsIntegral k (α : Ω) := (IsIntegral.of_finite k α).map (adjoin k (T : Set Ω)).val
  have e' := congrArg lift e
  rw [lift_adjoin_simple, lift_top] at e'
  have l : adjoin N (T : Set Ω) ≤ N⟮(α : Ω)⟯ := adjoin_le_iff.2 fun x q =>
    (adjoin_simple_le_iff (K := N⟮(α : Ω)⟯.restrictScalars k)).2 (mem_adjoin_simple_self N _) (e'.ge (subset_adjoin k _ q))
  obtain ⟨P, p⟩ := ((adjoin_simple_toSubalgebra_of_isAlgebraic (i.tower_top (A := N)).isAlgebraic).trans (Algebra.adjoin_singleton_eq_range_aeval N _)).le (l m)
  exact ⟨α, P, i, p⟩
theorem v105279 {N M : IntermediateField K Ω} (le : N ≤ M) (h : ∀ c ∈ M, IsAlgebraic k c → c ∈ N) {θ : Ω} (i : IsIntegral k θ) (P : N[X]) (m : aeval θ P ∈ M) : aeval θ P ∈ N := by
  have := tow (k := k) M
  have j : IsIntegral M θ := i.tower_top
  obtain ⟨μ, e, d, w097175⟩ := lifts_and_degree_eq_and_monic (f := (inclusion le).toRingHom) ((lifts_iff_coeff_lifts (minpoly M θ)).2 fun n => ⟨⟨_, h _ ((minpoly M θ).coeff n).2
    ((isIntegral_coeff_of_dvd _ _ (minpoly.monic i) (minpoly.monic j) (minpoly.dvd_map_of_isScalarTower k M θ) n).map (IsScalarTower.toAlgHom k M Ω)).isAlgebraic⟩, rfl⟩) (minpoly.monic j)
  have a : ∀ R : N[X], aeval θ (R.map (inclusion le).toRingHom) = aeval θ R := fun R => eval₂_map _ _ _
  have z := eq_zero_of_dvd_of_degree_lt (minpoly.dvd M θ (p := (P %ₘ μ).map (inclusion le).toRingHom - C ⟨_, m⟩) (by
    rw [map_sub, a, aeval_modByMonic_eq_self_of_root ((a μ).symm.trans (e ▸ minpoly.aeval M θ)), aeval_C]
    exact sub_self _)) ((degree_sub_le _ _).trans_lt (max_lt (degree_map_le.trans_lt (d ▸ degree_modByMonic_lt P w097175)) (degree_C_le.trans_lt (minpoly.degree_pos j))))
  have w := congrArg (fun Q => (coeff Q 0).1) (sub_eq_zero.1 z)
  simp only [coeff_map, coeff_C_zero] at w
  exact w ▸ ((P %ₘ μ).coeff 0).2
theorem w403806 [CharZero k] (M₁ M₂ : IntermediateField K Ω) (y : Ω) (le : M₁ ≤ M₂) (m : y ∈ M₂) (h : y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c}) :
    y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c ∧ c ∈ M₂} := by
  obtain ⟨N, hN⟩ : ∃ N, N = M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c ∧ c ∈ M₂} := ⟨_, rfl⟩
  have l : M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c} ≤ (adjoin N {c : Ω | IsAlgebraic k c}).restrictScalars K :=
    sup_le (fun x q => (adjoin N _).algebraMap_mem ⟨x, (le_sup_left.trans hN.ge) q⟩) (adjoin_le_iff.2 (subset_adjoin N _))
  obtain ⟨θ, P, i, rfl⟩ := v418731 N (l h)
  exact hN.le (v105279 (hN.trans_le (sup_le le (adjoin_le_iff.2 fun _ q => q.2))) (fun c q a => (le_sup_right.trans hN.ge) (subset_adjoin K _ ⟨a, q⟩)) i P m)
end w341306.w348766
