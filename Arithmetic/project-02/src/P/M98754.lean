import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem w043754 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hM : w476863 L t) :
    ∀ s : Finset Ω, (∀ c ∈ s, c ≠ 0) → w181039 fun b : w267866 L t => ∀ c ∈ s, b.1 c = 1 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨1, one_ne_zero, fun b _ c hc => by simp at hc⟩
  | @insert c s hcs ih =>
    intro h
    have h1 : w181039 fun b : w267866 L t => b.1 c = 1 := ⟨c, h c (Finset.mem_insert_self c s), fun b hb => hb⟩
    have h2 := ih fun d hd => h d (Finset.mem_insert_of_mem hd)
    obtain ⟨a, ha, hab⟩ := hM.both _ _ h1 h2
    refine ⟨a, ha, fun b hb d hd => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact (hab b hb).1
    · exact (hab b hb).2 d hd

private theorem w844508 {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0) (p : Polynomial Ω)
    (h : ∀ k ∈ p.support, b (p.coeff k) = 1) : w902116 b p ≤ 1 ∧ (p ≠ 0 → w902116 b p = 1) := by
  have hle : w902116 b p ≤ 1 := Finset.sup_le fun k hk => (h k hk).le
  refine ⟨hle, fun hp => le_antisymm hle ?_⟩
  obtain ⟨k, hk⟩ := Polynomial.nonempty_support_iff.2 hp
  calc (1 : ℝ≥0) = b (p.coeff k) := (h k hk).symm
    _ ≤ w902116 b p := Finset.le_sup (f := fun k => b (p.coeff k)) hk

theorem w486652 : w709672 := by
  intro hC hA hP w282145 hS L Ω F _ _ _ _ _ _ t ht x a hx
  have hM := hA.mean L Ω t ht
  have : FiniteDimensional (IntermediateField.adjoin Ω ({x} : Set F)) F := (hC.w438562 Ω F x hx).1
  set K := IntermediateField.adjoin Ω ({x} : Set F) with hK
  set p := minpoly K a with hp
  have hint : IsIntegral K a := IsIntegral.of_finite K a
  have w295639 : p.Monic := minpoly.monic hint
  have w795580 : 0 < p.natDegree := minpoly.natDegree_pos hint
  choose r s hrs using fun j : ℕ => (IntermediateField.mem_adjoin_simple_iff Ω ((p.coeff j : K) : F)).1 (p.coeff j).2
  obtain ⟨a0, ha0, hab⟩ := w043754 hM ((Finset.range p.natDegree).biUnion fun j =>
      (r j).support.image (r j).coeff ∪ (s j).support.image (s j).coeff) (by
    intro c hc
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at hc
    obtain ⟨j, -, ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩⟩ := hc
    · exact Polynomial.mem_support_iff.1 hk
    · exact Polynomial.mem_support_iff.1 hk)
  refine ⟨a0, ha0, fun b hb w hw => ?_⟩
  have w573381 := hS L Ω t ht b
  have w264725 := hab b hb
  have hG := (w282145 L Ω F b.1 w573381 w x hw).1
  have hc : ∀ j < p.natDegree, w ((p.coeff j : K) : F) ≤ 1 := by
    intro j hj
    have hr : ∀ k ∈ (r j).support, b.1 ((r j).coeff k) = 1 := fun k hk => w264725 _ (Finset.mem_biUnion.2
      ⟨j, Finset.mem_range.2 hj, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)⟩)
    have hs : ∀ k ∈ (s j).support, b.1 ((s j).coeff k) = 1 := fun k hk => w264725 _ (Finset.mem_biUnion.2
      ⟨j, Finset.mem_range.2 hj, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)⟩)
    by_cases hs0 : s j = 0
    · rw [hrs j, hs0]
      simp
    · rw [hrs j, map_div₀, hG, hG, (w844508 _ _ hs).2 hs0, div_one]
      exact (w844508 _ _ hr).1
  by_contra hgt
  rw [not_le] at hgt
  have h0 : Polynomial.aeval a p = 0 := minpoly.aeval K a
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, w295639.coeff_natDegree, one_smul] at h0
  have heq : a ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i • a ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h0
  have hle : w (a ^ p.natDegree) ≤ w a ^ (p.natDegree - 1) := by
    rw [heq, Valuation.map_neg]
    refine Valuation.map_sum_le _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [Algebra.smul_def, map_mul, map_pow]
    calc w (algebraMap K F (p.coeff i)) * w a ^ i ≤ 1 * w a ^ (p.natDegree - 1) :=
          mul_le_mul' (hc i hi') (pow_le_pow_right₀ hgt.le (by omega))
      _ = w a ^ (p.natDegree - 1) := one_mul _
  rw [map_pow] at hle
  exact absurd hle (not_le.2 (pow_lt_pow_right₀ hgt (Nat.sub_lt w795580 one_pos)))

end w439130.w902588.w984841
