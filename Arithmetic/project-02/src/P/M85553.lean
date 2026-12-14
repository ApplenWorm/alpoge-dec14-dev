import P.M35447

namespace w439130.w902588.w647378.w287671

open PowerSeries

section w046834

variable {Ω F B : Type} [Field Ω] [Field F] [Algebra Ω F] [CommRing B] [IsDomain B]

variable (Ω) in
def w288856 (φ : F →+* B) (A : Subring B) (hA : ∀ c : Ω, φ (algebraMap Ω F c) ∈ A) :
    IntermediateField Ω F where
  carrier := {f | ∃ u ∈ A, ∃ v ∈ A, v ≠ 0 ∧ φ f * v = u}
  mul_mem' := by
    rintro f g ⟨u, hu, v, w573381, w961853, hf⟩ ⟨u', hu', v', hv', w934044, hg⟩
    exact ⟨u * u', A.mul_mem hu hu', v * v', A.mul_mem w573381 hv', mul_ne_zero w961853 w934044,
      by rw [map_mul, ← hf, ← hg]; ring⟩
  add_mem' := by
    rintro f g ⟨u, hu, v, w573381, w961853, hf⟩ ⟨u', hu', v', hv', w934044, hg⟩
    exact ⟨u * v' + u' * v, A.add_mem (A.mul_mem hu hv') (A.mul_mem hu' w573381), v * v',
      A.mul_mem w573381 hv', mul_ne_zero w961853 w934044, by rw [map_add, ← hf, ← hg]; ring⟩
  algebraMap_mem' c := ⟨_, hA c, 1, A.one_mem, one_ne_zero, mul_one _⟩
  inv_mem' := by
    rintro f ⟨u, hu, v, w573381, w961853, hf⟩
    by_cases h0 : f = 0
    · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [h0]⟩
    · have hφ : φ f ≠ 0 := (map_ne_zero φ).mpr h0
      refine ⟨v, w573381, u, hu, ?_, ?_⟩
      · rw [← hf]
        exact mul_ne_zero hφ w961853
      · rw [← hf, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h0, map_one, one_mul]

end w046834

section Coeffs

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {V : Submodule Ω F} {ι : Type}

open Classical in
noncomputable def v716576 (b : Module.Basis ι Ω V) (G : PowerSeries F) (l : ι) : PowerSeries Ω :=
  PowerSeries.mk fun n => if h : coeff n G ∈ V then b.repr ⟨coeff n G, h⟩ l else 0

open Classical in
theorem w977375 [Fintype ι] (b : Module.Basis ι Ω V) (G : PowerSeries F)
    (hG : ∀ n, coeff n G ∈ V) :
    ∑ l, PowerSeries.map (algebraMap Ω F) (v716576 b G l) * C (b l : F) = G := by
  ext n
  rw [map_sum]
  simp only [coeff_mul_C, coeff_map, v716576, coeff_mk, hG n, ↓reduceDIte]
  have h := congrArg Subtype.val (b.sum_repr ⟨coeff n G, hG n⟩)
  rw [Submodule.coe_sum] at h
  simpa [Algebra.smul_def] using h

open Classical in
theorem w825664 (b : Module.Basis ι Ω V) (G : PowerSeries F) (v : V)
    (hG : constantCoeff G = (v : F)) (l : ι) : constantCoeff (v716576 b G l) = b.repr v l := by
  have h : coeff 0 G = (v : F) := by rw [coeff_zero_eq_constantCoeff_apply, hG]
  have w573381 : coeff 0 G ∈ V := h ▸ v.2
  rw [← coeff_zero_eq_constantCoeff_apply, v716576, coeff_mk]
  simp only [w573381, ↓reduceDIte]
  congr 2
  exact Subtype.ext h

end Coeffs

end w439130.w902588.w647378.w287671
