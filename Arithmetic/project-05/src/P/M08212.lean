module
public import P.M73354

@[expose] public section

namespace w439130.V.v992012

open w351061 MvPolynomial

theorem w119114 (P : Pair) (g p : MvPolynomial (Fin (P.M + 1)) ℚ) : aeval P.x p ∈ P.v108557 g := by
  have hp : aeval P.x p ∈ Algebra.adjoin ℚ (Set.range P.x) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  exact Algebra.adjoin_mono (Set.subset_insert _ _) hp

theorem w763949 (P : Pair) (a : P.K) :
    ∃ p q : MvPolynomial (Fin (P.M + 1)) ℚ, aeval P.x q ≠ 0 ∧ a = aeval P.x p / aeval P.x q := by
  have ha : a ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
    rw [P.w501751]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := (IntermediateField.mem_adjoin_iff_div).1 ha
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨p, rfl⟩ := hr
  obtain ⟨q, rfl⟩ := hs
  by_cases hq : aeval P.x q = (0 : P.K)
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

theorem w301048 : w481768 := by
  classical
  intro P A hA
  obtain ⟨t, rfl⟩ := hA
  choose p q hq hpq using w763949 P
  refine ⟨∏ a ∈ t, q a, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hq a
  · refine Algebra.adjoin_le fun a ha => ?_
    have hg : aeval P.x (∏ b ∈ t, q b) = aeval P.x (q a) * aeval P.x (∏ b ∈ t.erase a, q b) := by
      rw [← map_mul, Finset.mul_prod_erase t q ha]
    have w713276 : aeval P.x (∏ b ∈ t.erase a, q b) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun b _ => hq b
    have key : a = aeval P.x (p a) * aeval P.x (∏ b ∈ t.erase a, q b) * (aeval P.x (∏ b ∈ t, q b))⁻¹ := by
      rw [hg]
      conv_lhs => rw [hpq a]
      field_simp [hq a, w713276]
    rw [key]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (w119114 P _ _) (w119114 P _ _))
      (P.w389097 _)

end w439130.V.v992012
