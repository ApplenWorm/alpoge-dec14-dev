module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w430892.w990336
open MvPolynomial

theorem w034500 {L ι : Type} [Field L] [CharZero L] [Fintype ι] (S : Finset (ι → L))
    (hS : ∀ v ∈ S, v ≠ 0) : ∃ t : ι → ℕ, (∀ i, t i ≤ S.card) ∧ ∀ v ∈ S, ∑ i, (t i : L) * v i ≠ 0 := by
  classical
  let lin : (ι → L) → MvPolynomial ι L := fun v => ∑ i, C (v i) * X i
  have heval : ∀ v (x : ι → L), eval x (lin v) = ∑ i, x i * v i := fun v x => by
    simp [lin, mul_comm]
  have w745081 : ∀ v ∈ S, lin v ≠ 0 := by
    intro v w573381 h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hS v w573381)
    have := congrArg (fun p : MvPolynomial ι L => p.coeff (Finsupp.single i 1)) h
    simp only [lin, coeff_sum, coeff_C_mul, coeff_X'] at this
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_left_inj one_ne_zero, hj])
      (by simp)] at this
    simp at this
    exact hi this
  have w717103 : ∀ v, (lin v).totalDegree ≤ 1 := fun v =>
    (totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ =>
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (totalDegree_X i).le))
  let Q := ∏ v ∈ S, lin v
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr w745081
  have w382668 : Q.totalDegree ≤ S.card :=
    (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun v _ => w717103 v).trans (by simp))
  by_contra! h
  let G : ι → Finset L := fun _ => (Finset.range (S.card + 1)).image fun m : ℕ => (m : L)
  have hG : ∀ i, (G i).card = S.card + 1 := fun i => by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  refine hQ (eq_zero_of_eval_zero_at_prod_finset _ G (fun i => ?_) fun x hx => ?_)
  · rw [hG i, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree Q i).trans w382668
  · choose m hm w978027 using fun i => Finset.mem_image.mp (hx i)
    obtain ⟨v, w573381, w961853⟩ := h m fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm i))
    rw [show x = fun i => (m i : L) from funext fun i => (w978027 i).symm]
    simp only [Q, map_prod]
    exact Finset.prod_eq_zero w573381 (by rw [heval]; exact w961853)

end w387988.w430892.w990336
