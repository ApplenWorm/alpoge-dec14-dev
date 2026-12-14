module

public import P.M46962

@[expose] public section

namespace w439130.w250134.w453766

open NumberField

private theorem w510178 {K : Type} [Field K] [NumberField K]
    (t : Finset K) : ∃ n : ℕ, 1 ≤ n ∧ ∀ x ∈ t, IsIntegral ℤ ((n : K) * x) := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have : Algebra.IsAlgebraic ℤ K := Algebra.IsAlgebraic.trans ℤ ℚ K
  obtain ⟨y, hy, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ t
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, fun x hx => ?_⟩
  have h := hint x hx
  rw [zsmul_eq_mul] at h
  rcases Int.natAbs_eq y with hy' | hy'
  · rwa [hy', Int.cast_natCast] at h
  · rw [hy', Int.cast_neg, Int.cast_natCast, neg_mul] at h
    simpa using h.neg

theorem w231787 : w134527 := by
  intro K _ _ E _ _ _ _ M ι b hM
  classical
  obtain ⟨G, rfl⟩ := hM
  obtain ⟨n, hn, hint⟩ := w510178
    (G.biUnion fun g => (b.repr g).support.image (b.repr g))
  refine ⟨n, hn, fun s hs => ?_⟩
  induction hs using Submodule.span_induction with
  | mem g hg =>
    intro a
    by_cases ha : a ∈ (b.repr g).support
    · exact hint _ (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ ha⟩)
    · rw [Finsupp.notMem_support_iff.mp ha, mul_zero]
      exact isIntegral_zero
  | zero => simpa using fun _ => (isIntegral_zero : IsIntegral ℤ (0 : K))
  | add x y _ _ hx hy =>
    intro a
    simpa [mul_add] using (hx a).add (hy a)
  | smul c x _ hx =>
    intro a
    have hc : IsIntegral ℤ (c : K) := c.2
    rw [← algebraMap_smul K c x, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_left_comm]
    exact hc.mul (hx a)

end w439130.w250134.w453766
