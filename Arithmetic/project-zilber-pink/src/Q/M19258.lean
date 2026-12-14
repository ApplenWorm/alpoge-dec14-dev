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

private theorem w245635 (v u : σ) : v384309 (k := k) v (X u) =
    if u = v then Polynomial.X else Polynomial.C (X u) := by
  simp [v384309]

private theorem w890284 (v : σ) (a : k) : v384309 (k := k) v (C a) = Polynomial.C (C a) := by
  simp [v384309, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem w817998 (v : σ) : v384309 (k := k) v (X v) = Polynomial.X := by
  simp [w245635]
theorem w871458 (v : σ) (f : MvPolynomial σ k) : (v384309 v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [w890284, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p u hp =>
    rw [map_mul, Polynomial.eval_mul, hp, w245635]
    split_ifs with h <;> simp [h]
theorem w839697 {v : σ} {s : Set σ} (w573381 : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : v384309 v g = Polynomial.C g := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hg
  obtain ⟨p, rfl⟩ := hg
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, w890284]
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp =>
    rw [map_mul, map_mul, hp, rename_X, w245635, if_neg (fun h : (u : σ) = v => w573381 (h ▸ u.2)),
      Polynomial.C_mul]
def w584355 (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem w584355.add (hP : w584355 S P) (hQ : w584355 S Q) : w584355 S (P + Q) := by
  intro r
  rw [Polynomial.coeff_add]
  exact S.add_mem (hP r) (hQ r)
theorem w584355.v121055 (hP : w584355 S P) (hQ : w584355 S Q) : w584355 S (P - Q) := by
  intro r
  rw [Polynomial.coeff_sub]
  exact S.sub_mem (hP r) (hQ r)
theorem w584355.mul (hP : w584355 S P) (hQ : w584355 S Q) : w584355 S (P * Q) := by
  intro r
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hP x.1) (hQ x.2)
theorem w584355.C {a : MvPolynomial σ k} (ha : a ∈ S) : w584355 S (Polynomial.C a) := by
  intro r
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [ha, S.zero_mem]
theorem w584355.v235622 (m : ℕ) : w584355 S (Polynomial.X ^ m) := by
  intro r
  rw [Polynomial.coeff_X_pow]
  split_ifs
  exacts [S.one_mem, S.zero_mem]
theorem w584355.X : w584355 S Polynomial.X := by
  simpa using w584355.v235622 (S := S) 1
theorem w584355.v367928 (hP : w584355 S P) : w584355 S (Polynomial.derivative P) := by
  intro r
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (Subalgebra.natCast_mem S r) S.one_mem)
theorem w897613 {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    w584355 (supported k (s \ {v})) (v384309 v f) := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hf
  obtain ⟨p, rfl⟩ := hf
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, w890284]
    exact w584355.C (Subalgebra.algebraMap_mem _ a)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p u hp =>
    rw [map_mul, map_mul, rename_X, w245635]
    refine hp.mul ?_
    split_ifs with h
    exacts [w584355.X, w584355.C (X_mem_supported.mpr ⟨u.2, h⟩)]
theorem w916171 {v : σ} {s : Set σ} (w573381 : v ∉ s) (hP : w584355 (supported k s) P) :
    v384309 v (P.eval (X v)) = P := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, w817998, w839697 w573381 (hP r)]
theorem w745193 {v : σ} {s : Set σ} (w573381 : v ∉ s) (hP : w584355 (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← w916171 w573381 hP, h, map_zero]
end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def w685942 (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem w097510 (δ : Derivation k A A) (P : A[X]) (r : ℕ) :
    (w685942 δ P).coeff r = δ (P.coeff r) := by
  simp only [w685942, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
theorem w998489 (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (w685942 δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have w081924 : ∀ P Q : A[X], w685942 δ (P + Q) = w685942 δ P + w685942 δ Q := fun P Q => by
    ext; simp [w097510]
  have w295639 : ∀ n (a : A), w685942 δ (Polynomial.monomial n a) = Polynomial.monomial n (δ a) :=
    fun n a => by ext; simp [w097510, Polynomial.coeff_monomial, apply_ite δ]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add, hP, hQ, w081924, Polynomial.derivative_add]
    ring
  | monomial n a =>
    simp [w295639, Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    ring
end Dc

end w903179
end w548559
