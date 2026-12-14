import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w232366
open Set MvPolynomial
variable {Ω R σ κ : Type} [Field Ω] [Field R] [Algebra Ω R]

theorem w239670 [Fintype σ] (δ : Derivation Ω R R) (f : σ → R) (P : MvPolynomial σ Ω) : δ (aeval f P) = ∑ b, δ (f b) * aeval f (pderiv b P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, ih, map_add, pderiv_X, Pi.single_apply, apply_ite (aeval f), map_zero, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    exact congrArg₂ _ (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
theorem v111333 (f : σ → R) (n : ℕ) (Q : MvPolynomial σ Ω) : (aeval (fun b => Polynomial.C (f b) * Polynomial.X) Q : Polynomial R).coeff n = aeval f (homogeneousComponent n Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial s a =>
    have : (aeval (fun b => Polynomial.C (f b) * Polynomial.X) (monomial s a) : Polynomial R) = Polynomial.C (aeval f (monomial s a)) * Polynomial.X ^ s.degree := by
      simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, map_mul, map_prod, map_pow,
        Polynomial.algebraMap_apply, mul_assoc]
    rw [this, Polynomial.coeff_C_mul_X_pow, homogeneousComponent_of_mem (isHomogeneous_monomial a rfl), apply_ite (aeval f), map_zero]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]

variable [CharZero Ω] [Fintype κ] [DecidableEq κ] {D : κ → Derivation Ω R R} {f : Option κ → R}
  (w : (Matrix.of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det ≠ 0)
include w
theorem w424390 (n : ℕ) (P : MvPolynomial (Option κ) Ω) (h : P.IsHomogeneous n) (z : aeval f P = 0) : P = 0 := by
  induction n generalizing P with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h.totalDegree_le)] at z ⊢
    rw [aeval_C, map_eq_zero] at z
    rw [z, C_0]
  | succ n ih =>
    have e := h.sum_X_mul_pderiv
    have v := Matrix.eq_zero_of_mulVec_eq_zero w (v := fun b => aeval f (pderiv b P)) (_root_.funext fun a => by
      cases a with
      | none => simpa [z, Matrix.mulVec, dotProduct] using congrArg (aeval f) e
      | some a => exact (w239670 (D a) f P).symm.trans (by rw [z, map_zero]; rfl))
    rw [Finset.sum_eq_zero fun b _ => by rw [ih _ h.pderiv (congrFun v b), mul_zero]] at e
    exact (nsmul_eq_zero_iff.1 e.symm).resolve_right n.succ_ne_zero
theorem w514916 {y : κ → R} (hy : IsTranscendenceBasis Ω y) (V : Submodule Ω R) (m : ∀ b, f b ∈ V) {l : ℕ} {d : R} (hd : d ∈ V ^ l) (d0 : d ≠ 0) :
    ∃ l', ∃ d' ∈ V ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (l + l') ∧ d * d' = aeval f P := by
  obtain ⟨g, hg⟩ : ∃ g : Option κ → Polynomial R, g = fun b => Polynomial.C (f b) * Polynomial.X := ⟨_, rfl⟩
  have i : AlgebraicIndependent Ω g := algebraicIndependent_iff.2 fun Q z => (sum_homogeneousComponent Q).symm.trans (Finset.sum_eq_zero fun n _ =>
    w424390 w n _ (homogeneousComponent_isHomogeneous n Q) (by rw [← v111333, ← hg, z, Polynomial.coeff_zero]))
  have b := i.isTranscendenceBasis_of_trdeg_le_of_finite (by
    rw [← trdeg_add_eq Ω R, ← hy.cardinalMk_eq_trdeg, Polynomial.trdeg_of_isDomain, Cardinal.mk_option])
  let S : Subalgebra Ω (Polynomial R) :=
    { carrier := {p | ∀ n, p.coeff n ∈ V ^ n}
      mul_mem' := fun p q n => by
        rw [Polynomial.coeff_mul]
        exact sum_mem fun c e => by rw [← show c.1 + c.2 = n by simpa using e, pow_add]; exact Submodule.mul_mem_mul (p _) (q _)
      add_mem' := fun p q n => by rw [Polynomial.coeff_add]; exact add_mem (p n) (q n)
      algebraMap_mem' := fun c n => by
        rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
        split_ifs with e
        · rw [e, pow_zero]; exact Submodule.algebraMap_mem c
        · exact zero_mem _ }
  have w097175 : ∀ n a, a ∈ V ^ n → Polynomial.monomial n a ∈ S := fun n a h j => by
    rw [Polynomial.coeff_monomial]
    split_ifs with e
    exacts [e ▸ h, zero_mem _]
  obtain ⟨t, mt, ⟨r, w093127⟩, w575353, e⟩ := (b.isAlgebraic.1 (Polynomial.monomial l d)).exists_nonzero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero fun z => d0 ((Polynomial.monomial_eq_zero_iff _ _).1 z))
  obtain ⟨Q, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval Ω g).le w093127
  have w014643 : t ∈ S := Algebra.adjoin_le (S := S) (union_subset (range_subset_iff.2 fun b => by
    rw [congrFun hg b, Polynomial.C_mul_X_eq_monomial]; exact w097175 1 _ (by rw [pow_one]; exact m b)) (singleton_subset_iff.2 (w097175 l d hd))) ((Algebra.adjoin_union_eq_adjoin_adjoin Ω _ _).ge mt)
  replace e : Polynomial.monomial l d * t = aeval g Q := e
  have t0 : t ≠ 0 := fun z => w575353 (Subtype.ext (e.symm.trans (by rw [z, mul_zero]; rfl)))
  have c : d * t.leadingCoeff = aeval f (homogeneousComponent (l + t.natDegree) Q) := by rw [← v111333, ← hg, ← e, add_comm, Polynomial.coeff_monomial_mul, Polynomial.leadingCoeff]
  exact ⟨_, _, w014643 t.natDegree, _, fun z => mul_ne_zero d0 (Polynomial.leadingCoeff_ne_zero.2 t0) (c.trans (by rw [z, map_zero])), homogeneousComponent_isHomogeneous _ Q, c⟩
end w803620.w232366
