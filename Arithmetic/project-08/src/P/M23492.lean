import P.M06805

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

variable {E E' K L ι : Type} [Field E] [Field E'] [Field K] [Field L] [Algebra E K] [Algebra E' L]
  {V : ValuationSubring K} {ρ : V →+* L} (hρ : ∀ f, ρ f = 0 ↔ V.valuation f.1 < 1)
  (hE : ∀ f : V, f.1 ∈ (algebraMap E K).range → ρ f ∈ (algebraMap E' L).range)
  {u : ι → V} (hu : LinearIndependent E' fun i => ρ (u i))
include hρ hE hu

theorem w676039 (s : Finset ι) (c : ι → E) :
    (∀ i ∈ s, V.valuation (algebraMap E K (c i)) ≤ V.valuation (∑ i ∈ s, c i • (u i).1)) ∧
      ∃ a : E, V.valuation (∑ i ∈ s, c i • (u i).1) = V.valuation (algebraMap E K a) := by
  by_cases h : ∀ i ∈ s, c i = 0
  · exact ⟨fun i hi => by simp [h i hi], 0, by rw [Finset.sum_eq_zero fun i hi => by simp [h i hi]]; simp⟩
  obtain ⟨j, hj, hc⟩ : ∃ j ∈ s, c j ≠ 0 := by simpa using h
  obtain ⟨i, hi, hm⟩ := s.exists_max_image (fun i => V.valuation (algebraMap E K (c i))) ⟨j, hj⟩
  have h0 : 0 < V.valuation (algebraMap E K (c i)) := (zero_lt_iff.2 (by simpa using hc)).trans_le (hm j hj)
  have hc : c i ≠ 0 := by simpa using h0.ne'
  suffices e : V.valuation (∑ i ∈ s, c i • (u i).1) = V.valuation (algebraMap E K (c i)) from
    ⟨fun k hk => e ▸ hm k hk, _, e⟩
  have hd : ∀ k : s, algebraMap E K (c k / c i) ∈ V := fun k => (V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_div₀]; exact (div_le_one₀ h0).2 (hm k k.2))
  choose e he using fun k : s => hE ⟨_, hd k⟩ ⟨_, rfl⟩
  let x : V := ∑ k : s, ⟨_, hd k⟩ * u k
  have hx : ¬ V.valuation x.1 < 1 := fun z => by
    have := Fintype.linearIndependent_iff.1 (hu.comp _ Subtype.val_injective) e
      (by simpa [x, Algebra.smul_def, he] using (hρ x).2 z) ⟨i, hi⟩
    simpa [hc] using (hρ _).1 ((he ⟨i, hi⟩).symm.trans (by rw [this, map_zero]))
  have : ∑ i ∈ s, c i • (u i).1 = algebraMap E K (c i) * x.1 := by
    rw [← s.sum_coe_sort, show x.1 = V.subtype x from rfl, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = _ * (algebraMap E K _ * _)
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hc, Algebra.smul_def]
  rw [this, map_mul, (V.valuation_le_one x).eq_of_not_lt hx, mul_one]

theorem w196459 : LinearIndependent E fun i => (u i).1 := by
  refine linearIndependent_iff'.2 fun s c h i hi => ?_
  simpa [h] using (w676039 hρ hE hu s c).1 i hi

theorem w498800 {f : K} (hf : f ∈ Submodule.span E (Set.range fun i => (u i).1)) :
    ∃ a : E, V.valuation f = V.valuation (algebraMap E K a) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  exact (w676039 hρ hE hu _ c).2

theorem w815468 {G : Subring E} (hG : ∀ a, algebraMap E K a ∈ V → a ∈ G) {f : K}
    (hf : f ∈ Submodule.span E (Set.range fun i => (u i).1)) (hV : f ∈ V) :
    f ∈ Submodule.span G (Set.range fun i => (u i).1) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ (⟨c i, hG _ ((V.valuation_le_one_iff _).1 ?_)⟩ : G)
    (Submodule.subset_span ⟨i, rfl⟩)
  exact ((w676039 hρ hE hu _ c).1 i hi).trans ((V.valuation_le_one_iff _).2 hV)

end w439130.w705092.Field
