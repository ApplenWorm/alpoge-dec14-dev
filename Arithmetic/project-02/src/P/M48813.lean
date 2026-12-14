import P.M14858
import P.M54676
import P.M32220

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace w505145

variable {L K : Type} [Field L] [Field K] [Algebra L K] [w030724 L K]

theorem w565913 (D : v211053 L K) (h : ∀ Q, 0 ≤ D Q) (S : Finset (w877358 L K)) :
    ∑ Q ∈ S, D Q ≤ D.v957260 := by
  classical
  unfold v211053.v957260 Finsupp.sum
  rw [← Finset.sum_filter_ne_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro Q hQ
    exact Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hQ).2
  · intro Q _ _
    exact h Q

end w505145

theorem w948572 : w737011 := by
  classical
  intro hC w775492 w301784 w774246 w538962 w784561 L K _ _ _ _ X E φ e ζ d s hP j
  have hI := hC.w335429
  have hM := hC.w633397
  have hfr := (w784561 L K X E φ e ζ d s hP).2.1
  have w375690 := (w784561 L K X E φ e ζ d s hP).2.2.1
  unfold v490912
  by_cases hm : finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) = 0
  · rw [hm]; simp
  have hfo : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hP.pos, hP.pow⟩
  obtain ⟨h, Z, w512847, -⟩ := w774246 L K φ hfo
  have := hC.w807625 L K
  obtain ⟨P, w144009⟩ := Infinite.exists_notMem_finset Z
  have hper : Function.minimalPeriod (v089970 φ) P = orderOf φ := by
    by_contra hc
    exact w144009 ((w512847 P).2 hc)
  have w716797 : FiniteDimensional L (X.R 2 E) := hC.w581873 L K _
  have w072954 : FiniteDimensional L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨O, w970075, w186381⟩ := (w538962 L K P).2 _ w072954
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : w877358 L K, Q.v494659 (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have w800715 : ∀ i ∈ O, -(2 * X.K P + E P) ≤ i := by
    intro i hi
    obtain ⟨q, hq, w190203, rfl⟩ := (w186381 i).1 hi
    have := (P.w428718 w190203).1 ((hmem q).1 (Submodule.mem_inf.1 hq).1 P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  have w313416 : O.Nonempty := by
    rw [← Finset.card_pos, w970075]
    exact Nat.pos_of_ne_zero hm
  have w487710 : O.max' w313416 ∈ O := O.max'_mem w313416
  have hcard : (O.card : ℤ) ≤ O.max' w313416 + (2 * X.K P + E P) + 1 := by
    have hsub : O ⊆ Finset.Icc (-(2 * X.K P + E P)) (O.max' w313416) :=
      fun i hi => Finset.mem_Icc.2 ⟨w800715 i hi, O.le_max' i hi⟩
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  obtain ⟨q, hq, w190203, w884245⟩ := (w186381 _).1 w487710
  have hqW := (Submodule.mem_inf.1 hq).1
  have w679150 : pull X φ q = ζ ^ j • q := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hq).2
  have hζ : ζ ^ j ≠ 0 := pow_ne_zero _ (hP.prim.ne_zero (Nat.pos_iff_ne_zero.1 hP.pos))
  have hD : ∀ Q, (v964276 L q + ((2 : ℤ) • X.K + E)) Q = Q.v121985 q + 2 * X.K Q + E Q := by
    intro Q
    rw [Finsupp.add_apply, v432712 hC.w907986 w190203]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hinv : ∀ Q : w877358 L K, (v964276 L q + ((2 : ℤ) • X.K + E)) (v089970 φ Q) =
      (v964276 L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q
    have h1 := ((w775492 L K K X X φ).2.2 Q (v089970 φ Q) rfl).1 q w190203
    have h2 : φ q * X.D (φ X.x) ^ 2 = algebraMap L K (ζ ^ j) * q := by
      show pull X φ q = _
      rw [w679150, Algebra.smul_def]
    rw [h2, (v089970 φ Q).w107207 hM hC.w041664 hζ] at h1
    rw [hD, hD, hP.inv Q]
    linarith
  have w571671 : ∀ i : ℕ, (v964276 L q + ((2 : ℤ) • X.K + E)) ((v089970 φ)^[i] P) =
      (v964276 L q + ((2 : ℤ) • X.K + E)) P := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hinv, ih]
  have w373106 : Set.InjOn (fun i => (v089970 φ)^[i] P) (Finset.range (orderOf φ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < Function.minimalPeriod (v089970 φ) P := by rw [hper]; exact Finset.mem_range.1 ha
    have hb' : b < Function.minimalPeriod (v089970 φ) P := by rw [hper]; exact Finset.mem_range.1 hb
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha' hb').1 hab
  have hD0 : ∀ Q, 0 ≤ (v964276 L q + ((2 : ℤ) • X.K + E)) Q := fun Q => by
    have := (Q.w428718 w190203).1 ((hmem q).1 hqW Q)
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  have w325597 := w505145.w565913 _ hD0 ((Finset.range (orderOf φ)).image fun i => (v089970 φ)^[i] P)
  rw [v211053.w763942, hC.w962636 L K q w190203, zero_add] at w325597
  have w744491 : ∀ Q ∈ (Finset.range (orderOf φ)).image (fun i => (v089970 φ)^[i] P),
      ((finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) : ℤ) - 1) ≤
        (v964276 L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [w571671 i, hD, w884245]
    omega
  have w182475 := Finset.card_nsmul_le_sum _ _ _ w744491
  rw [Finset.card_image_of_injOn w373106, Finset.card_range, nsmul_eq_mul] at w182475
  have w795580 := hP.deg
  zify at hfr w795580 ⊢
  nlinarith

end w439130.w902588.w526801
