module
public import P.M69194

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}

theorem w848596 {M ι : Type} [Field M] [Algebra M L] {u : ι → L} (hu : ∀ i, u i ∈ R.W)
    (h : ∀ (s : Finset ι) (c : ι → M), ∑ i ∈ s, R.v711957 (algebraMap M L (c i)) * R.v711957 (u i) = 0 →
      ∀ i ∈ s, R.v711957 (algebraMap M L (c i)) = 0)
    (s : Finset ι) (c : ι → M) {i : ι} (hi : i ∈ s) :
    R.v055553 (algebraMap M L (c i)) ≤ R.v055553 (∑ j ∈ s, c j • u j) := by
  classical
  obtain ⟨i0, w802658, hmax⟩ := s.exists_max_image (fun j => R.v055553 (algebraMap M L (c j))) ⟨i, hi⟩
  refine (hmax i hi).trans ?_
  by_cases h0 : c i0 = 0
  · simp [h0]
  have w961853 : 0 < R.v055553 (algebraMap M L (c i0)) := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff, map_eq_zero]
    exact h0
  by_contra hlt
  rw [not_le] at hlt
  set a : ι → M := fun j => c j / c i0 with w112074
  have hva : ∀ j, R.v055553 (algebraMap M L (a j)) =
      R.v055553 (algebraMap M L (c j)) / R.v055553 (algebraMap M L (c i0)) := by
    intro j
    simp only [w112074, map_div₀]
  have w437021 : ∀ j ∈ s, algebraMap M L (a j) ∈ R.W := by
    intro j hj
    rw [w800039, hva j, div_le_one₀ w961853]
    exact hmax j hj
  have hS : ∑ j ∈ s, c j • u j = c i0 • ∑ j ∈ s, a j • u j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, w112074, mul_div_cancel₀ _ h0]
  have hlt' : R.v055553 (∑ j ∈ s, a j • u j) < 1 := by
    rw [hS, Algebra.smul_def, map_mul] at hlt
    have := hlt
    rw [← mul_one (R.v055553 (algebraMap M L (c i0))), mul_assoc, one_mul] at this
    exact (mul_lt_mul_iff_right₀ w961853).mp this
  have hmem : ∀ j ∈ s, a j • u j ∈ R.W := fun j hj => by
    rw [Algebra.smul_def]
    exact mul_mem (w437021 j hj) (hu j)
  have w310528 : ∑ j ∈ s, a j • u j ∈ R.W := R.W.sum_mem hmem
  have hres : ∑ j ∈ s, R.v711957 (algebraMap M L (a j)) * R.v711957 (u j) = 0 := by
    rw [← (v802981 w310528).mpr hlt', w540089 hmem]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Algebra.smul_def, w307955 (w437021 j hj) (hu j)]
  have := h s a hres i0 w802658
  simp [w112074, div_self h0] at this

variable {ι : Type} {u : ι → L}

theorem w808210.w904435 (hu : R.w808210 u) (i : ι) : R.v055553 (u i) = 1 :=
  w275686.mp (hu.linearIndependent.ne_zero i)

theorem w808210.w842702 (hu : R.w808210 u) (s : Finset ι) (c : ι → k) {i : ι}
    (hi : i ∈ s) : R.v055553 (algebraMap k L (c i)) ≤ R.v055553 (∑ j ∈ s, c j • u j) := by
  refine w848596 hu.mem (fun t d hd j hj => ?_) s c hi
  simp only [w976139, ← Algebra.smul_def] at hd ⊢
  rw [linearIndependent_iff'.mp hu.linearIndependent t (fun j => R.w593247 (d j)) hd j hj, map_zero]

theorem w808210.w479337 (hu : R.w808210 u) (s : Finset ι) (c : ι → k) :
    ∑ j ∈ s, c j • u j ∈ R.W ↔ ∀ i ∈ s, c i ∈ R.w946951 := by
  constructor
  · intro h i hi
    rw [ValuationSubring.mem_comap, w800039]
    exact (hu.w842702 s c hi).trans (w800039.mp h)
  · intro h
    exact R.W.sum_mem fun j hj => (w544606 (h j hj) (hu.mem j)).1

theorem w808210.w637495 (hu : R.w808210 u) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k) : ∃ i ∈ s, R.v055553 (∑ j ∈ s, c j • u j) = R.v055553 (algebraMap k L (c i)) := by
  obtain ⟨i0, w802658, hmax⟩ := s.exists_max_image (fun j => R.v055553 (algebraMap k L (c j))) hs
  refine ⟨i0, w802658, le_antisymm ?_ (hu.w842702 s c w802658)⟩
  refine Valuation.map_sum_le _ fun j hj => ?_
  rw [Algebra.smul_def, map_mul, hu.w904435, mul_one]
  exact hmax j hj

theorem w808210.w930800 (hu : R.w808210 u) : LinearIndependent k u := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  have := hu.w842702 s g hi
  rw [hg, map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact (FaithfulSMul.algebraMap_injective k L) (by rw [this, map_zero])

theorem w808210.comp {κ : Type} (hu : R.w808210 u) {e : κ → ι} (he : Function.Injective e) :
    R.w808210 (u ∘ e) :=
  ⟨fun i => hu.mem (e i), hu.linearIndependent.comp e he⟩

theorem w808210.w995038 (hu : R.w808210 u) :
    R.w389292 (Submodule.span k (Set.range u)) =
      Submodule.span w091031 (Set.range fun i => R.v711957 (u i)) := by
  classical
  apply le_antisymm
  · rw [w192130]
    intro f hf
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    by_cases hW : (c.sum fun i a => a • u i) ∈ R.W
    · have hc := (hu.w479337 c.support c).mp hW
      have hmem : ∀ j ∈ c.support, c j • u j ∈ R.W := fun j hj => (w544606 (hc j hj) (hu.mem j)).1
      rw [Finsupp.sum, w540089 hmem]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [(w544606 (hc j hj) (hu.mem j)).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [w162003 hW]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact w905055.mpr ⟨u i, Submodule.subset_span ⟨i, rfl⟩, hu.mem i, rfl⟩

theorem w133870 {x : L} (hx : Transcendental w091031 (R.v711957 x)) :
    R.w808210 fun i : ℕ => x ^ i := by
  have hxW : x ∈ R.W := w800039.mpr (w091378 hx).le
  refine ⟨fun i => pow_mem hxW i, ?_⟩
  simp only [w953031]
  have hinj : LinearMap.ker (aeval (R := w091031) (R.v711957 x)).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx)
  have := (Polynomial.basisMonomials w091031).linearIndependent.map' _ hinj
  convert this using 1
  ext i
  simp

theorem w133170 {x : L} (hx : Transcendental w091031 (R.v711957 x)) : Transcendental k x := by
  have hli := (w133870 (R := R) hx).w930800
  refine transcendental_iff.mpr fun p hp => ?_
  rw [aeval_eq_sum_range] at hp
  have h0 := linearIndependent_iff'.mp hli _ (fun i => p.coeff i) hp
  ext n
  rw [coeff_zero]
  by_cases hn : n ≤ p.natDegree
  · exact h0 n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · exact coeff_eq_zero_of_natDegree_lt (not_le.mp hn)

end v760493

end w439130.w250134
