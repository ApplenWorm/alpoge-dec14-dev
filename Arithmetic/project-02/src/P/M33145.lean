import P.M31453
import P.M18424

noncomputable section
namespace w439130.v240138
open w563048.V IntermediateField Module

open Classical in
theorem w484939 (_h : w480372) : w970130 := by
  intro K L _ _ _ _ _ _ x tr
  have := w275895 tr
  have : CharZero K⟮x⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨d, w110546⟩ := w917704 (k := K) tr
  have hd : d ≠ 0 := fun e => by simp [e] at w110546
  obtain ⟨C, hC⟩ := w636393 hd
  have deg := (hC.v599583 hd).v957260.1
  refine ⟨(C.support.filter fun P => P.1 x ≤ 1).image fun P => P.ev x, fun T A hA => ?_⟩
  have w975141 := w307511.w941258 tr hd w110546 hC T A hA
  have split : C.degree = ∑ P ∈ A, C P + ∑ P ∈ C.support \ A, C P := by
    rw [Finsupp.degree_apply, ← Finset.sum_inter_add_sum_sdiff C.support A]
    congr 1
    exact Finset.sum_subset Finset.inter_subset_right fun P hA hP =>
      Finsupp.notMem_support_iff.1 fun h => hP (Finset.mem_inter.2 ⟨h, hA⟩)
  have fin : ∀ P ∉ A, P.1 x ≤ 1 := fun P hP => not_lt.1 fun c => hP ((hA P).2 (.inl c))
  have nn : ∀ P ∈ C.support \ A, 0 ≤ C P := fun P hP => by
    rw [w307511.w779733 hd w110546 tr hC]
    have := w307511.w206825 tr (fin P (Finset.mem_sdiff.1 hP).2)
    omega
  refine ⟨by linarith [Finset.sum_nonneg nn], fun h0 => ?_⟩
  have z : ∑ P ∈ C.support \ A, C P = 0 := Finset.sum_eq_zero fun P hP => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hP
    exact absurd ((hA P).2 (.inr (h0 (Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨h1, fin P h2⟩, rfl⟩)))) h2
  linarith

end w439130.v240138
