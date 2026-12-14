module
public import Q.M32042

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace w548559
namespace w903179
open MvPolynomial
open scoped Polynomial

section Theta
variable {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ]

def v384309 (v : σ) : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)

theorem w817998 (v : σ) : v384309 (k := k) v (X v) = Polynomial.X := by simp [v384309]

theorem w871458 (v : σ) (f : MvPolynomial σ k) : (v384309 v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [v384309, Polynomial.algebraMap_apply]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f u hf =>
    rw [map_mul, Polynomial.eval_mul, hf]
    simp only [v384309, aeval_X]
    split_ifs with h <;> simp [h]

theorem w839697 {v : σ} {s : Set σ} (w573381 : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : v384309 v g = Polynomial.C g := by
  rw [supported_eq_adjoin_X] at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have : u ≠ v := fun h => w573381 (h ▸ hu)
    simp [v384309, this]
  | algebraMap r => simp [v384309, Polynomial.algebraMap_apply]
  | add x y _ _ hx hy => rw [map_add, hx, hy, Polynomial.C_add]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, Polynomial.C_mul]

def w584355 (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem w584355.add (hP : w584355 S P) (hQ : w584355 S Q) : w584355 S (P + Q) := fun r => by
  rw [Polynomial.coeff_add]; exact S.add_mem (hP r) (hQ r)

theorem w584355.v121055 (hP : w584355 S P) (hQ : w584355 S Q) : w584355 S (P - Q) := fun r => by
  rw [Polynomial.coeff_sub]; exact S.sub_mem (hP r) (hQ r)

theorem w584355.mul (hP : w584355 S P) (hQ : w584355 S Q) : w584355 S (P * Q) := fun r => by
  rw [Polynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)

theorem w584355.C {a : MvPolynomial σ k} (ha : a ∈ S) : w584355 S (Polynomial.C a) := fun r => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem w584355.v235622 (m : ℕ) : w584355 S (Polynomial.X ^ m) := fun r => by
  rw [Polynomial.coeff_X_pow]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem w584355.X : w584355 S Polynomial.X := by
  simpa using w584355.v235622 (S := S) 1

theorem w584355.v367928 (hP : w584355 S P) : w584355 S (Polynomial.derivative P) := fun r => by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (S.natCast_mem r) S.one_mem)

theorem w897613 {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    w584355 (supported k (s \ {v})) (v384309 v f) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases h : u = v
    · simp only [v384309, aeval_X, h, if_true]; exact w584355.X
    · simp only [v384309, aeval_X, h, if_false]
      exact w584355.C (X_mem_supported.mpr ⟨hu, h⟩)
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    exact w584355.C (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

theorem w916171 {v : σ} {s : Set σ} (w573381 : v ∉ s) (hP : w584355 (supported k s) P) :
    v384309 v (P.eval (X v)) = P := by
  calc v384309 v (P.eval (X v))
      = v384309 v (∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * X v ^ r) := by
        rw [Polynomial.eval_eq_sum_range]
    _ = ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
        simp only [map_sum, map_mul, map_pow, w839697 w573381 (hP _), w817998]
    _ = P := P.as_sum_range_C_mul_X_pow.symm

theorem w745193 {v : σ} {s : Set σ} (w573381 : v ∉ s) (hP : w584355 (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← w916171 w573381 hP, h, map_zero]

end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def w685942 (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem w097510 (δ : Derivation k A A) (P : A[X]) (r : ℕ) : (w685942 δ P).coeff r = δ (P.coeff r) := by
  classical
  simp only [w685942, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]

theorem w998489 (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (w685942 δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have hd : Polynomial.derivative P = ∑ r ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff r * r) * Polynomial.X ^ (r - 1) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, hd, w685942]
  simp only [map_sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end Dc

end w903179
end w548559
