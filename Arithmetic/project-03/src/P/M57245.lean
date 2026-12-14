module
public import P.M60685

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}

variable {x : L}

theorem w137260 (hx : Transcendental w091031 (R.v711957 x)) {c : L} (hc : c ∈ k⟮x⟯)
    (hW : c ∈ R.W) : ∃ a b : R.w946951[X], R.v055553 (aeval x b) = 1 ∧ c = aeval x a / aeval x b := by
  classical
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k _).mp hc
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨-, i, hi⟩ := w042951 (R := R) hx s
  have hsi : s.coeff i ≠ 0 := by
    intro h0
    apply hs
    rw [← Valuation.zero_iff R.v055553, hi, h0, map_zero, map_zero]
  have hu : algebraMap k L (s.coeff i)⁻¹ ≠ 0 := by simpa using hsi
  have hs' : R.v055553 (aeval x (C (s.coeff i)⁻¹ * s)) = 1 := by
    rw [map_mul, aeval_C, map_mul, hi, ← map_mul, ← map_mul, inv_mul_cancel₀ hsi, map_one, map_one]
  have hq : aeval x r / aeval x s = aeval x (C (s.coeff i)⁻¹ * r) / aeval x (C (s.coeff i)⁻¹ * s) := by
    simp only [map_mul, aeval_C]
    rw [mul_div_mul_left _ _ hu]
  have hs0 : aeval x (C (s.coeff i)⁻¹ * s) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs'
    exact zero_ne_one hs'
  have hr' : R.v055553 (aeval x (C (s.coeff i)⁻¹ * r)) ≤ 1 := by
    have : aeval x (C (s.coeff i)⁻¹ * r) = aeval x r / aeval x s * aeval x (C (s.coeff i)⁻¹ * s) := by
      rw [hq, div_mul_cancel₀ _ hs0]
    rw [this, map_mul, hs', mul_one]
    exact w800039.mp hW
  have hcoeff : ∀ p : k[X], R.v055553 (aeval x p) ≤ 1 → ∀ j, p.coeff j ∈ R.w946951 := fun p hp j =>
    ValuationSubring.mem_comap.mpr
      (w800039.mpr (((w042951 (R := R) hx p).1 j).trans hp))
  obtain ⟨a, ha, -⟩ := w812934 (hcoeff _ hr')
  obtain ⟨b, hb, -⟩ := w812934 (hcoeff _ hs'.le)
  refine ⟨a, b, ?_, ?_⟩
  · rw [← aeval_map_algebraMap k, hb, hs']
  · rw [hq, ← ha, ← hb, aeval_map_algebraMap, aeval_map_algebraMap]

theorem w840009 (hx : Transcendental w091031 (R.v711957 x)) {c : L} (hc : c ∈ k⟮x⟯) :
    R.v711957 c ∈ w091031⟮R.v711957 x⟯ := by
  by_cases hW : c ∈ R.W
  · obtain ⟨a, b, hb, rfl⟩ := w137260 hx hc hW
    have hxW : x ∈ R.W := w800039.mpr (w091378 hx).le
    rw [(w690201 (w643550 hxW a).1 hb).2, (w643550 hxW a).2, (w643550 hxW b).2]
    have hmem : ∀ p : w091031[X], aeval (R.v711957 x) p ∈ w091031⟮R.v711957 x⟯ := fun p =>
      algebra_adjoin_le_adjoin w091031 _ (aeval_mem_adjoin_singleton w091031 _)
    exact div_mem (hmem _) (hmem _)
  · rw [w162003 hW]
    exact zero_mem _

variable {ι : Type} [Fintype ι] {y : ι → L}

theorem w012146.w888504 (h : R.w012146 x y) (c : ι → k⟮x⟯) (j : ι) :
    R.v055553 (c j : L) ≤ R.v055553 (∑ j, c j • y j) := by
  refine w848596 (M := k⟮x⟯) h.mem (fun s d hd i hi => ?_) Finset.univ c
    (Finset.mem_univ j)
  have hmem : ∀ i, R.v711957 (d i : L) ∈ w091031⟮R.v711957 x⟯ := fun i =>
    w840009 h.w712338.transcendental (d i).2
  have := linearIndependent_iff'.mp h.linearIndependent s (fun i => ⟨_, hmem i⟩) hd i hi
  exact congrArg Subtype.val this

theorem w012146.w479337 (h : R.w012146 x y) (c : ι → k⟮x⟯) :
    ∑ j, c j • y j ∈ R.W ↔ ∀ j, (c j : L) ∈ R.W := by
  constructor
  · intro hs j
    exact w800039.mpr ((h.w888504 c j).trans (w800039.mp hs))
  · intro hc
    refine R.W.sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hc j) (h.mem j)

theorem w012146.w454350 [w523590 k L] (h : R.w012146 x y) {f : L} (hf : f ∈ R.W) :
    ∃ c : ι → k⟮x⟯, (∀ j, (c j : L) ∈ R.W) ∧ f = ∑ j, c j • y j := by
  have hmem : f ∈ Submodule.span k⟮x⟯ (Set.range y) := by
    rw [h.w455334]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮x⟯).mp hmem
  exact ⟨c, (h.w479337 c).mp (hc ▸ hf), hc.symm⟩

theorem w012146.w691509 [w523590 k L] (h : R.w012146 x y) {f : L} (hf : f ∈ R.W) (i : ℕ) :
    ((minpoly k⟮x⟯ f).coeff i : L) ∈ R.W := by
  set O : ValuationSubring k⟮x⟯ := R.W.comap (algebraMap k⟮x⟯ L)
  let N : Submodule O L := Submodule.span O (Set.range y)
  have hN : ∀ g ∈ R.W, g ∈ N := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := h.w454350 hg
    refine Submodule.sum_mem _ fun j _ => ?_
    have : c j • y j = (⟨c j, ValuationSubring.mem_comap.mpr (hc j)⟩ : O) • y j := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have w493987 : ∀ g ∈ N, g ∈ R.W := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      exact h.mem j
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a g _ hg =>
      rw [Algebra.smul_def]
      exact mul_mem (ValuationSubring.mem_comap.mp a.2) hg
  have hint : IsIntegral O f := by
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range y)) f fun g hg => ?_
    · intro hb
      have h1 := hN 1 R.W.one_mem
      rw [hb, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    · exact hN _ (mul_mem hf (w493987 g hg))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hint, coeff_map]
  exact ValuationSubring.mem_comap.mp ((minpoly O f).coeff i).2

end v760493

end w439130.w250134
