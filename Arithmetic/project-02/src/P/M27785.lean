import P.M09759

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {g k : ℕ} {C : w569116 ℂ g}

private def w453518 (C : w569116 ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem w591053 (hC : C.v225906) {j : ℕ} (hj : j ∈ C.w658876) : w453518 C j = 0 :=
  Subtype.ext (hC.zero j hj)

theorem v059528 (cl : w325526) (hC : C.v225906) :
    ∃ e : Module.Basis {j : ℕ // j ∉ C.w658876} ℂ C.ring, ∀ j, (e j).1 = C.f j := by
  have hli : LinearIndependent ℂ fun j : {j : ℕ // j ∉ C.w658876} => w453518 C j := by
    refine linearIndependent_iff'.2 fun s c h i hi => ?_
    have h' := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) h
    simp only [AddSubmonoidClass.coe_finsetSum, v419449, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      w453518, ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at h'
    rw [Finset.sum_eq_single_of_mem i hi] at h'
    · simpa [hC.w730648 _ i.2 _ i.2] using h'
    · intro j _ hj
      rw [hC.w730648 _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext e).symm, smul_zero]
  refine ⟨Module.Basis.mk hli fun y _ => ?_, fun j => by rw [Module.Basis.mk_apply]; rfl⟩
  obtain ⟨m, hm⟩ := w529827 y.1
  have hy : y = ∑ j ∈ Finset.range (m + 1), y.1.coeff (-(j : ℤ)) • w453518 C j := Subtype.ext (by
    simpa only [AddSubmonoidClass.coe_finsetSum, v419449, w453518] using (cl g ℂ C hC).2.1 y.1 y.2 m hm)
  rw [hy]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  by_cases hj : j ∈ C.w658876
  · rw [w591053 hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

theorem w020598 (cl : w325526) (w733344 : w223670) (hC : C.v225906)
    (e : Module.Basis {j : ℕ // j ∉ C.w658876} ℂ C.ring) (he : ∀ j, (e j).1 = C.f j) (A' : Subalgebra ℂ C.ring) {δ : ℕ}
    (hδ : Module.rank ℂ (C.ring ⧸ Subalgebra.toSubmodule A') = δ) (hk : 0 < k) (w424746 : 2 * (g + δ) ≤ k) :
    Subalgebra.toSubmodule A' ⊔ Submodule.span ℂ (e '' ((Finset.range k).subtype (· ∉ C.w658876))) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨y', hy', a, h⟩ := w722133 cl w733344 hC A' hδ hk w424746 y
  have hy : y = y' + ∑ j, a j • w453518 C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, v419449, w453518] using h)
  rw [hy]
  refine Submodule.add_mem_sup hy' (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  by_cases hj : j.1 ∈ C.w658876
  · rw [w591053 hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, by simp, Subtype.ext (he _)⟩

theorem w592163 (cl : w325526) (hC : C.v225906) (e : Module.Basis {j : ℕ // j ∉ C.w658876} ℂ C.ring)
    (he : ∀ j, (e j).1 = C.f j) (hk : 2 * g ≤ k) (hk' : k ∉ C.w658876)
    (a : ((Finset.range k).subtype (· ∉ C.w658876)) → ℂ) :
    w371391 k (e ⟨k, hk'⟩ + ∑ i : ((Finset.range k).subtype (· ∉ C.w658876)), a i • e i : C.ring).1 := by
  have hf : w371391 k (C.f k) := (((cl g ℂ C hC).2.2.2.1 k hk _).2 ⟨0, by simp [shift]⟩).2
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, v419449, he]
  refine hf.w011910 (w523920.v078602 fun i _ => w523920.smul _ fun n hn => ?_)
  have hi : i.1.1 < k := Finset.mem_range.1 (Finset.mem_subtype.1 i.2)
  exact (cl g ℂ C hC).2.2.1 _ n (by omega) (by omega)

end w439130.w705092.w742786
