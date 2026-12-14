module
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w986079
open MvPolynomial

theorem w631971 {R B n : Type} [CommRing R] [CommRing B] [Algebra R B] [Fintype n] [DecidableEq n]
    (p : MvPolynomial n R) (a v : n → B) :
    aeval (fun l => (TrivSqZeroExt.inl (a l) + TrivSqZeroExt.inr (v l) : DualNumber B)) p =
      TrivSqZeroExt.inl (aeval a p) + TrivSqZeroExt.inr (∑ l, aeval a (pderiv l p) * v l) := by
  induction p using MvPolynomial.induction_on with
  | C c => ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext <;> simp [add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp [pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_comm, mul_left_comm,
        add_comm]
      simp only [apply_ite, map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _)

theorem w090289 {R L n : Type} [CommRing R] [Field L] [Algebra R L] [Fintype n] [DecidableEq n]
    (p q : MvPolynomial n R) (b : n)
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] (z : n → A), z b = 1 → aeval z p = aeval z q)
    (u v : n → L) (hu : u b = 1) (w573381 : v b = 0) :
    ∑ l, aeval u (pderiv l p) * v l = ∑ l, aeval u (pderiv l q) * v l := by
  have hz := h (DualNumber L) (fun l => TrivSqZeroExt.inl (u l) + TrivSqZeroExt.inr (v l))
    (by simp [hu, w573381])
  rw [w631971, w631971] at hz
  simpa using congrArg TrivSqZeroExt.snd hz

theorem w232889 {R A B n m : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (f : MvPolynomial m R) (Λ : m → MvPolynomial n A) (u v : n → B) :
    ∑ l, aeval u (pderiv l (aeval Λ f)) * v l =
      ∑ j, aeval (fun i => aeval u (Λ i)) (pderiv j f) * ∑ l, aeval u (pderiv l (Λ j)) * v l := by
  have hd : ∀ l, pderiv l (aeval Λ f) = ∑ j, aeval Λ (pderiv j f) * pderiv l (Λ j) := fun l => by
    simpa using w671996.v259204 ((pderiv l : Derivation A (MvPolynomial n A) _).restrictScalars R) Λ f
  have he : ∀ g : MvPolynomial m R, aeval u (aeval Λ g) = aeval (fun i => aeval u (Λ i)) g := fun g =>
    comp_aeval_apply (f := Λ) ((aeval u).restrictScalars R) g
  simp only [hd, map_sum, map_mul, he, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem w492357 {R A n m : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq n] [DecidableEq m]
    (P : MvPolynomial (n ⊕ m) R) (z : m → A) (l : n) :
    pderiv l (aeval (Sum.elim X fun s => C (z s)) P : MvPolynomial n A) =
      aeval (Sum.elim X fun s => C (z s)) (pderiv (Sum.inl l) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with i | s
    · simp [hp, pderiv_X, Pi.single_apply, apply_ite]
    · simp [hp, pderiv_X, Pi.single_apply]

end w387988.w430892.w986079
