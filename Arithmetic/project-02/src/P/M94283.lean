import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w311298 : w005174 := by
  intro cl k F _ _ _ _ X
  have hM := cl.w633397
  have hA := cl.w252861
  have hloc : ∀ (P : w877358 k F) n f, f ∈ v807956 P n ↔ P.v494659 n f := by
    intro P n f
    refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
    induction hf using Submodule.span_induction with
    | mem f hf => exact hf
    | zero => exact P.w919951 n
    | add f g _ _ hf hg => exact hA k F P n f g hf hg
    | smul c f _ hf =>
      rw [Algebra.smul_def]
      simpa using P.w058150 hM (P.w133803 cl.w041664 c) hf
  refine ⟨hloc, fun E => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext f
    rw [cl.w335429, Submodule.mem_iInf]
    exact forall_congr' fun P => (hloc P _ f).symm
  · intro E' f hf f' hf'
    rw [cl.w335429] at hf hf' ⊢
    intro P
    rw [Finsupp.add_apply, neg_add]
    exact P.w058150 hM (hf P) (hf' P)
  · intro f
    by_cases hf : f = 0
    · simp [hf, w877358.v494659]
    · refine ((cl.w907986 k F f hf).union E.support.finite_toSet).subset ?_
      intro P hP
      simp only [Set.mem_setOf_eq] at hP
      by_contra w713276
      simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
        not_not] at w713276
      obtain ⟨h1, h2⟩ := w713276
      exact hP (Or.inr (by omega))
  · intro hg
    have rr := cl.w263489 k F X E
    have hpos : 0 < finrank k (w169090 k E) := by omega
    have w713276 : w169090 k E ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨f, hf, w029106⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
    exact ⟨f, hf, w029106⟩
  · intro hg P
    have nb := cl.w905596 k F E P hg
    have : FiniteDimensional k (w169090 k (E - Finsupp.single P 1)) := cl.w581873 k F _
    have hnot : ¬ w169090 k E ≤ w169090 k (E - Finsupp.single P 1) := fun hle => by
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hnot
    have w029106 : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
    refine ⟨f, hf, w029106, ?_⟩
    rw [cl.w335429] at hf hf'
    obtain ⟨Q, hQ⟩ := not_forall.1 hf'
    have hQP : Q = P := by
      by_contra w713276
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm w713276] using hf Q
    subst hQP
    have h1 := (Q.w428718 w029106).1 (hf Q)
    have h2 : ¬ (-((E - Finsupp.single Q 1 : v211053 k F) Q) ≤ Q.v121985 f) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  · intro f hf w029106 T
    have w157548 := cl.w962636 k F f w029106
    rw [cl.w335429] at hf
    have hnn : ∀ P, 0 ≤ (v964276 k f + E) P := fun P => by
      rw [Finsupp.add_apply, v432712 cl.w907986 w029106]
      have := (P.w428718 w029106).1 (hf P)
      omega
    have hsum : ∑ P ∈ T, (P.v121985 f + E P) = ∑ P ∈ T, (v964276 k f + E) P := Finset.sum_congr rfl fun P _ => by
      rw [Finsupp.add_apply, v432712 cl.w907986 w029106]
    have w795580 : E.v957260 = (v964276 k f + E).v957260 := by rw [w763942, w157548, zero_add]
    rw [hsum, w795580]
    calc ∑ P ∈ T, (v964276 k f + E) P = ∑ P ∈ T.filter (· ∈ (v964276 k f + E).support), (v964276 k f + E) P := by
          rw [Finset.sum_filter_of_ne]
          intro P _ h
          exact Finsupp.mem_support_iff.2 h
      _ ≤ ∑ P ∈ (v964276 k f + E).support, (v964276 k f + E) P :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => (Finset.mem_filter.1 hP).2) (fun P _ _ => hnn P)
      _ = (v964276 k f + E).v957260 := rfl
  · intro hg P h
    have hb : X.R 1 (-E) = ⊥ := cl.w171880 k F (1 • X.K + -E) (by
      rw [w763942, w706039, one_mul, w354840, cl.w350606 k F X]
      omega)
    have w637352 := (cl.w055158 k F X E {P} fun _ => h).2 (by
      intro q hq
      rw [hb, Submodule.mem_bot] at hq
      subst hq
      simp [Frame.v163401, w877358.v010477, w877358.v511322])
    obtain ⟨f, h1, h2⟩ := w637352
    exact ⟨f, h1 P (Finset.mem_singleton_self P), fun P' hP' => h2 P' (by simpa using hP')⟩

end w439130.w902588.v878938
