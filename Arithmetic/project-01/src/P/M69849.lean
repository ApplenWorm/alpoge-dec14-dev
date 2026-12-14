import P.M55354
import P.M25015

set_option autoImplicit false
noncomputable section
namespace w258468.w038827
open MvPolynomial Set

theorem w493969 (w072722 : w258468.w243048) (w499272 : w258468.w764964) (w292559 : w341306.w618655.w087046) : w258468.w605234 := by
  rintro ⟨c, cc, hc⟩ w142688 ⟨B, w010438, hB⟩
  obtain ⟨R, w229224, hR⟩ := w072722
  have c1 : Computable fun s => (s + 1) * (c s + 1) := ((w292559 _ _).2 Computable.succ (Computable.succ.comp cc)).2.1
  refine ⟨fun s => B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1))), w010438.comp ((w292559 _ _).2 c1 (w229224.comp c1)).1, ?_⟩
  rintro s K _ _ - n w131407 z D l u n0 w357546 top ⟨P, P0, Ps, w495851⟩ ⟨w702372, u0, w884060, w170323⟩ w733006
  obtain ⟨χ, ir, w561389, id⟩ := gen w499272 w357546.tb.1 P0 w495851
  obtain ⟨b, w910061, w398963⟩ := hc s n w131407 χ (w561389.trans Ps) ir
  obtain ⟨M, w801339, A, dA, w942729, w594299, φ, w425015, hφ⟩ := w142688 K n b z χ id w398963
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (s + 1) * (c s + 1) := ⟨_, rfl⟩
  have t1 : s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t2 : c s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have w823203 : s * (c s + 1) ≤ τ := hτ ▸ Nat.mul_le_mul_right _ (Nat.le_succ s)
  have w748634 : b * (n + 1) ≤ τ := hτ ▸ (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul (Nat.succ_le_succ w131407) (w910061.trans (Nat.le_succ _)))
  have w160042 : aeval z (A 0) ≠ 0 := fun e => (w942729 0).1 (div_eq_zero_iff.2 (.inl e))
  have w312707 : ∀ i, (A i).totalDegree ≤ c s + 1 := fun i => (dA i).trans (by omega)
  have r := hR τ ℂ (n + 1) (by omega) _ K z (fun i => if h : i.1 < M + 1 then A ⟨i, h⟩ else 0) (A 0) ⟨{χ}, fun Q q => (mem_singleton_iff.1 q).symm ▸ by omega, rfl⟩ (w814753 id)
    (fun i => by
      split_ifs
      · exact (w312707 _).trans t2
      · exact totalDegree_zero.trans_le (Nat.zero_le _)) ((w312707 _).trans t2)
  show l ≤ B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1)))
  rw [← hτ]
  refine (Nat.le_mul_of_pos_right l (Nat.succ_pos (c s))).trans (hB (τ + R τ) ℂ K w357546.fg (Fin n) _ D w357546 inferInstance ⟨⟨0, n0⟩⟩ (M + 1) (by omega) _ (l * (c s + 1))
    (aeval z (A 0) * u ^ (c s + 1)) ⟨0, div_self w160042⟩ (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 w594299)))) w942729
    (rel r (Nat.le_add_left _ _) (range_subset_iff.2 fun i => ⟨⟨i, by omega⟩, by simp only [i.2, dif_pos]⟩) (by rw [Fintype.card_fin, Fintype.card_fin]; omega))
    ⟨Nat.mul_pos w702372 (Nat.succ_pos _), mul_ne_zero w160042 (pow_ne_zero _ u0), w113447 w884060 _ _ fun O o => w972899 o z w312707 (w312707 0), fun j w271445 => ?_⟩ fun m m0 => ?_)
  · rw [mul_assoc]
    refine (w170323 _ (Nat.mul_pos (Nat.succ_pos _) w271445)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (w823203.trans (Nat.le_add_right _ _))
  · obtain ⟨g, w586492, hg⟩ := w733006 trivial m m0
    have := w113447 hg (φ ^ (n + 1)) 1 (w' := fun O => w803620.ht (fun i => aeval z (A i) / aeval z (A 0)) O ^ (τ + R τ)) fun O o => by
      rw [pow_one, map_pow, ← mul_pow]
      refine (pow_le_pow_left' (hφ O o) _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right' (v122109 _ O) (w748634.trans (Nat.le_add_right _ _))
    rw [mul_one] at this
    exact ⟨_, mul_ne_zero (pow_ne_zero _ w425015) (pow_ne_zero _ w586492), this⟩
end w258468.w038827
