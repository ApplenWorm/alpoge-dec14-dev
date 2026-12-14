import P.M20203
import P.M85140

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

open Polynomial in
theorem w585415 : w322220 := by
  intro L Ω F _ _ _ _ _ _ t hB _ b w z hz s c
  have := hB.closed
  have A : ∀ (n : ℕ) (p : Polynomial Ω), p.natDegree = n → ∀ i, b.1 (p.coeff i) ≤ w (aeval z p) := by
    intro n
    induction n with
    | zero =>
      intro p hp i
      rw [eq_C_of_natDegree_eq_zero hp, aeval_C, hz.w214752, coeff_C]
      split_ifs <;> simp
    | succ n ih =>
      intro p hp i
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
      obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hr
      have q0 : q ≠ 0 := fun h => by simp [h] at hp
      rw [natDegree_mul (X_sub_C_ne_zero r) q0, natDegree_X_sub_C] at hp
      have h := ih q (by omega)
      have h2 : ∀ j, b.1 (r * q.coeff j) ≤ max 1 (b.1 r) * w (aeval z q) := fun j =>
        map_mul b.1 _ _ ▸ mul_le_mul' (le_max_right _ _) (h j)
      rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, (hz r).2]
      rcases i with _ | i
      · simpa using h2 0
      · rw [coeff_X_sub_C_mul]
        exact b.1.map_sub_le ((h i).trans (le_mul_of_one_le_left' (le_max_left _ _))) (h2 _)
  refine le_antisymm (w.map_sum_le fun k hk => ?_) (Finset.sup_le fun k hk => ?_)
  · rw [hz.w567911, map_zpow₀, hz.w995748, one_zpow, mul_one]
    exact Finset.le_sup (f := fun k => b.1 (c k)) hk
  obtain ⟨N, hN⟩ := s.bddBelow
  have h := A _ (∑ j ∈ s, monomial (j - N).toNat (c j)) rfl (k - N).toNat
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem k hk, coeff_monomial_same, map_sum,
    Finset.sum_congr rfl (g := fun j => c j • z ^ j * z ^ (-N)), ← Finset.sum_mul, map_mul, map_zpow₀, hz.w995748,
    one_zpow, mul_one] at h
  · exact h
  · intro j hj
    rw [aeval_monomial, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hN hj)), Algebra.smul_def, mul_assoc,
      ← zpow_add₀ hz.v915263, sub_eq_add_neg]
  · intro j hj w713276
    have h1 := hN hj
    have h2 := hN hk
    exact coeff_monomial_of_ne _ (by omega)

end w439130.w902588.v349236
