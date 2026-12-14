module
public import P.M36452

@[expose] public section

namespace w439130.w290523.w451509.v686540

open MvPolynomial

private lemma w572046 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    w661807 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold w661807
  refine Finset.sum_subset h ?_
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]

theorem w480501 : w750528 := by
  intro σ P Q
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [w572046 (P + Q) (MvPolynomial.support_add),
    w572046 P hP, w572046 Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [hsum]
  exact Int.natAbs_add_le _ _

end w439130.w290523.w451509.v686540
