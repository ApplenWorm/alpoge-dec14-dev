import P.M14858
import P.M54676
import P.M32220

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace w819734

variable {L K : Type} [Field L] [Field K] [Algebra L K] [w030724 L K]

theorem w368087 (hC : w325526) (P : w877358 L K) {a b : K} (ha : a ≠ 0) (hb : P.v494659 (P.v121985 a + 1) b) :
    P.v121985 (a + b) = P.v121985 a := by
  rcases hb with hb | hb
  · rw [hb, add_zero]
  · by_cases w055743 : b = 0
    · rw [w055743, add_zero]
    · exact P.w762136 hC ha (by omega)

theorem w648953 (hC : w325526) (w301784 : w696799) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : w877358 L K)
    (h : v089970 φ P = P) (c : L) (v : K) (w573381 : v ≠ 0) (hT : pull X φ v = c • v) :
    c = w645499 φ P ^ (P.v121985 v + 2 * X.K P + 2) := by
  obtain ⟨-, -, hA⟩ := w301784 L K X
  have := ((hA φ φ).2.2.2.2.2.2 P h).2.1 v w573381
  rw [hT, Algebra.smul_def, mul_div_assoc, div_self w573381, mul_one,
    P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526] at this
  exact this.2

end w819734

theorem w390839 : w565801 := by
  classical
  intro hC hE w301784 w538962 w784561 L K _ _ _ _ X E φ e ζ d s hP P k O hfix w836948 hO
  have hR := (w784561 L K X E φ e ζ d s hP).1
  obtain ⟨-, hsup, hind⟩ := hE L K e ζ (pull X φ) (X.R 2 E) hR
  have w619250 : ∀ j ∈ O, ∃ v ∈ X.R 2 E, v ≠ 0 ∧ P.v121985 v + 2 * X.K P + 2 = j ∧
      pull X φ v = ζ ^ (j * k) • v := by
    intro j hj
    obtain ⟨q, hq, w190203, w884245⟩ := hO j hj
    rw [← hsup] at hq
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ q).1 hq
    have w296000 : ∀ i, (μ i : K) ∈ X.R 2 E := fun i => (Submodule.mem_inf.1 (μ i).2).1
    have w307834 : ∀ i, pull X φ (μ i) = ζ ^ i • (μ i : K) := fun i =>
      Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 (μ i).2).2
    have hdist : ∀ i ∈ range e, ∀ i' ∈ range e, (μ i : K) ≠ 0 → (μ i' : K) ≠ 0 →
        P.v121985 (μ i : K) = P.v121985 (μ i' : K) → i = i' := by
      intro i hi i' hi' h0 w918091 ho
      have e1 := w819734.w648953 hC w301784 X φ P hfix _ _ h0 (w307834 i)
      have e2 := w819734.w648953 hC w301784 X φ P hfix _ _ w918091 (w307834 i')
      rw [ho, ← e2] at e1
      exact hP.prim.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') e1
    have h1 : ∑ i ∈ (range e).filter (fun i => (μ i : K) ≠ 0), (μ i : K) = q :=
      (Finset.sum_filter_of_ne fun x _ hx => hx).trans hμ
    have w713276 : ((range e).filter (fun i => (μ i : K) ≠ 0)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.sum_empty] at h1
      exact w190203 h1.symm
    obtain ⟨i0, w802658, w159613⟩ :=
      ((range e).filter (fun i => (μ i : K) ≠ 0)).exists_min_image (fun i => P.v121985 (μ i : K)) w713276
    have hm0 := Finset.mem_filter.1 w802658
    have w220781 : P.v494659 (P.v121985 (μ i0 : K) + 1)
        (∑ i ∈ ((range e).filter (fun i => (μ i : K) ≠ 0)).erase i0, (μ i : K)) := by
      apply P.w479887 hC.w252861
      intro i hi
      obtain ⟨hii, his⟩ := Finset.mem_erase.1 hi
      have hm := Finset.mem_filter.1 his
      right
      have h2 := w159613 i his
      have h3 : P.v121985 (μ i : K) ≠ P.v121985 (μ i0 : K) := fun h => hii (hdist i hm.1 i0 hm0.1 hm.2 hm0.2 h)
      omega
    have w472461 : P.v121985 q = P.v121985 (μ i0 : K) := by
      rw [← h1, ← Finset.add_sum_erase _ _ w802658]
      exact w819734.w368087 hC P hm0.2 w220781
    refine ⟨μ i0, w296000 i0, hm0.2, by rw [← w472461]; exact w884245, ?_⟩
    rw [w307834 i0]
    congr 1
    have e1 := w819734.w648953 hC w301784 X φ P hfix _ _ hm0.2 (w307834 i0)
    rw [← w472461, w884245, w836948, zpow_natCast] at e1
    rw [e1, ← pow_mul, mul_comm]
  choose! v w002246 w961853 hvo w674706 using w619250
  have hli : LinearIndependent L (fun j : ↥O => v j) := by
    apply (w538962 L K P).1
    · intro j
      exact w961853 j j.2
    · intro a b h
      change P.v121985 (v a) = P.v121985 (v b) at h
      have ha := hvo a a.2
      have hb := hvo b b.2
      apply Subtype.ext
      have : ((a : ℕ) : ℤ) = (b : ℕ) := by rw [← ha, ← hb, h]
      exact_mod_cast this
  have := (hind ↥O (fun j : ↥O => v j) (fun j => j * k) hli (fun j => w002246 j j.2) (fun j => w674706 j j.2)).1
  exact (Finset.sum_coe_sort O (fun j => ((j * k % e : ℕ) : ℝ) / e)).symm.trans_le this

end w439130.w902588.w526801
