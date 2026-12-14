module
public import P.M36452

@[expose] public section

noncomputable section

namespace w439130.w290523.w451509.v686540

open MvPolynomial

namespace w712283

theorem w991755 {σ : Type} : w661807 (1 : MvPolynomial σ ℤ) = 1 := by
  unfold w661807
  rw [support_one]
  simp

theorem w002415 {σ : Type} : w439130.V.w618655.v992012 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := (w991755 (σ := σ)).le
  simp only [w661807] at h
  exact h

theorem w248387 (hM : w656885) {σ : Type} {P Q : MvPolynomial σ ℤ} {g h : ℕ}
    (hP : w439130.V.w618655.v992012 g P) (hQ : w439130.V.w618655.v992012 h Q) :
    w439130.V.w618655.v992012 (g + h) (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have hPQ : w661807 (P * Q) ≤ w661807 P * w661807 Q := hM P Q
  have hP2 : w661807 P ≤ 2 ^ g := hP.2
  have w376242 : w661807 Q ≤ 2 ^ h := hQ.2
  show w661807 (P * Q) ≤ 2 ^ (g + h)
  rw [pow_add]
  exact hPQ.trans (Nat.mul_le_mul hP2 w376242)

end w712283

open w712283 in
theorem w160920 : w656885 → w833065 := by
  intro hM ι σ s f g hs
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w002415 (σ := σ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact w248387 hM (hs i (Finset.mem_insert_self i s))
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

end w439130.w290523.w451509.v686540
