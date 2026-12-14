import Mathlib

set_option autoImplicit false
noncomputable section
namespace w419881.w581204
open MvPolynomial
variable {ι κ : Type}

theorem w829585 (π : κ → MvPolynomial ι ℂ) (h : ∀ i, (π i).totalDegree ≤ 1) (A : MvPolynomial κ ℂ) : (bind₁ π A).totalDegree ≤ A.totalDegree := by
  conv_lhs => rw [A.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' (h i))).trans (le_totalDegree hm))
theorem w279976 (π : κ → MvPolynomial ι ℂ) (x : ι → ℂ) (A : MvPolynomial κ ℂ) : eval x (bind₁ π A) = eval (fun k => eval x (π k)) A :=
  eval₂Hom_bind₁ _ _ _ _
theorem w107540 {A B : MvPolynomial κ ℂ} (h : A ∣ B) (n : B ≠ 0) : A.totalDegree ≤ B.totalDegree := totalDegree_le_of_dvd_of_isDomain h n

theorem w844389 (π : κ → MvPolynomial ι ℂ) (I : Ideal (MvPolynomial ι ℂ)) (h : ∀ A, bind₁ π A ∈ I → A = 0) :
    ∃ w : Ideal (MvPolynomial ι ℂ), w.IsPrime ∧ I ≤ w ∧ ∀ A, bind₁ π A ∈ w → A = 0 := by
  obtain ⟨w, p, l, d⟩ := I.exists_le_prime_disjoint ((nonZeroDivisors _).map (bind₁ π)) (Set.disjoint_left.2 fun a m ⟨A, n, e⟩ =>
    nonZeroDivisors.ne_zero n (h A (e ▸ m)))
  exact ⟨w, p, l, fun A m => by_contra fun n => Set.disjoint_left.1 d m ⟨A, mem_nonZeroDivisors_of_ne_zero n, rfl⟩⟩

theorem w390991 (π : κ → MvPolynomial ι ℂ) (q : Ideal (MvPolynomial ι ℂ)) :
    AlgebraicIndependent ℂ (fun k => Ideal.Quotient.mkₐ ℂ q (π k)) ↔ ∀ A, bind₁ π A ∈ q → A = 0 := by
  rw [algebraicIndependent_iff]
  refine forall_congr' fun A => imp_congr_left ?_
  rw [← comp_aeval_apply, ← Ideal.Quotient.eq_zero_iff_mem]
  rfl
theorem v159054 {r : ℕ} (π : Fin r → MvPolynomial ι ℂ) (q : Ideal (MvPolynomial ι ℂ)) [q.IsPrime] (h : ∀ A, bind₁ π A ∈ q → A = 0)
    (g : ∀ i, ∃ A ≠ 0, bind₁ (fun j => (_root_.finSuccEquiv r j).elim (X i) π) A ∈ q) : Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ q) = r := by
  have w465623 := (w390991 π q).2 h
  have al : ∀ i, IsAlgebraic (Algebra.adjoin ℂ (Set.range fun k => Ideal.Quotient.mkₐ ℂ q (π k))) (Ideal.Quotient.mkₐ ℂ q (X i)) := fun i => by
    by_contra n
    obtain ⟨A, w160042, m⟩ := g i
    refine w160042 ((w390991 _ q).1 ?_ A m)
    convert (AlgebraicIndependent.option_iff.2 ⟨w465623, n⟩).comp _ (_root_.finSuccEquiv r).injective using 1
    funext j
    rw [Function.comp_apply]
    cases _root_.finSuccEquiv r j <;> rfl
  rw [← (w465623.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ q a
  induction P using MvPolynomial.induction_on with
  | C c => exact isAlgebraic_algebraMap (algebraMap ℂ (Algebra.adjoin ℂ (Set.range fun k => Ideal.Quotient.mkₐ ℂ q (π k))) c)
  | add P Q a b => rw [map_add]; exact a.add b
  | mul_X P i a => rw [map_mul]; exact a.mul (al i)
end w419881.w581204
