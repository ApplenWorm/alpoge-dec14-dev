import P.M25305

section

noncomputable section
namespace w403962.w820376.v625783
open NumberField IsDedekindDomain

namespace w321638

theorem w101967 {L : Type} [Field L] (v : L → ℝ) (y : L) :
    w759676.w173320 v y = v y + max (v (1 - y)) 0 := by
  have h := max_zero_sub_max_neg_zero_eq_self (v y)
  unfold w759676.w173320
  linarith

theorem w927483 {L : Type} [Field L] [NumberField L] (w :
    w759676.w897378 L)
    (q : ℕ) {y : L}
    (h : w.valuation L y = 1) : w759676.w397832 w q y = 0 := by
  simp [w759676.w397832, w759676.w481559, h]

theorem w251938 {F : Type} [Field F] [NumberField F] (x : F) :
    w351061.ht x ≤ w351061.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) (1 - x)
  rw [sub_sub_cancel, Height.logHeight₁_one, totalWeight_eq_finrank] at h
  unfold w351061.ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

end w321638

open w321638 in
theorem w524882 : w321638 := by
  intro hP hC hH L F _ _ _ _ _ σ w τ x S hw hx0 hx1 hS
  have w732630 : σ x ≠ 0 := (map_ne_zero σ).2 hx0
  have h0 := hP L w τ (σ x) hw w732630
  have hh := hH hC L F σ w τ (1 - x) hw (sub_ne_zero.2 (Ne.symm hx1))
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  unfold w759676.w039379 at h0 hh
  simp only [map_sub, map_one, finsum_eq_sum_of_fintype] at h0 hh ⊢
  simp only [w101967, map_sub, map_one]
  have hA : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L, id (w759676.w397832 (w q) q (g (σ x))) *
      Real.log (q : ℕ)) =
      ∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, w759676.w397832 (w q) q (g (σ x)) * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra w569101
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [w927483 _ _ (hS q w569101 g).1]
  have hB : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L,
      max (w759676.w397832 (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ)) = ∑ q ∈ S, ∑ g : L
          ≃ₐ[ℚ] L,
          max (w759676.w397832 (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra w569101
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [w927483 _ _ (hS q w569101 g).2]
  rw [hA] at h0
  rw [hB] at hh
  have hsplit : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L,
      (w759676.w397832 (w q) q (g (σ x)) + max (w759676.w397832 (w q) q (1 - g
          (σ x))) 0) *
        Real.log (q : ℕ)) + ∑ g : L ≃ₐ[ℚ] L,
        (-Real.log ‖τ (g (σ x))‖ + max (-Real.log ‖1 - τ (g (σ x))‖) 0) =
      ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, w759676.w397832 (w q) q (g (σ x)) * Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖) +
        ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, max (w759676.w397832 (w q) q (1 - g (σ x))) 0 *
            Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, max (-Real.log ‖1 - τ (g (σ x))‖) 0) := by
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hz : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, w759676.w397832 (w q) q (g (σ x)) * Real.log (q :
      ℕ)) +
      ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖ = 0 := by
    simpa [div_eq_zero_iff, hn.ne'] using h0
  rw [hsplit, hz, zero_add]
  linarith [w251938 x]

end w403962.w820376.v625783
