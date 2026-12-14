module
public import P.M36452

@[expose] public section

noncomputable section

namespace w439130.w290523.w451509.v686540

open MvPolynomial

namespace w656885

private lemma w572046 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    w661807 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold w661807
  refine Finset.sum_subset hs ?_
  intro a _ ha
  simp [MvPolynomial.notMem_support_iff.mp ha]

private lemma w983077 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [w572046 (P + Q) (MvPolynomial.support_add),
    w572046 P hP, w572046 Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (congrArg Int.natAbs (by simp : (P + Q).coeff a = P.coeff a + Q.coeff a)).le.trans
    (Int.natAbs_add_le _ _)

private lemma w396325 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

private lemma w979642 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    w661807 (monomial m c) ≤ c.natAbs := by
  classical
  unfold w661807
  rw [MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simp

end w656885

open w656885 in
theorem w775919 : w656885 := by
  intro σ P Q
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [hPQ]
  calc w661807 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, w661807 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        w396325 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (w396325 _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Int.natAbs_mul]
        exact w979642 _ _
    _ = w661807 P * w661807 Q := by
        rw [w661807, w661807, Finset.sum_mul_sum]

end w439130.w290523.w451509.v686540
