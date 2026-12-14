module

public import P.M70657

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

namespace w517305

def w661807 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w572046 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    w661807 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem w983077 {σ : Type} (P Q : MvPolynomial σ ℤ) : w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w572046 (P + Q) support_add, w572046 P Finset.subset_union_left,
    w572046 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _

theorem w396325 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

theorem w979642 {σ : Type} (m : σ →₀ ℕ) (r : ℤ) : w661807 (monomial m r) ≤ r.natAbs := by
  classical
  rw [w572046 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem w366653 {σ : Type} (P Q : MvPolynomial σ ℤ) : w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (w396325 _ _).trans ?_
  rw [w661807, w661807, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (w396325 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact w979642 _ _

theorem w370471 {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) : w661807 (P ^ k) ≤ w661807 P ^ k := by
  induction k with
  | zero =>
    have h := w979642 (0 : σ →₀ ℕ) 1
    rwa [monomial_zero', C_1] at h
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w366653 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem w402108 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    w661807 (rename f P) ≤ w661807 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w396325 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [rename_monomial]
  exact w979642 _ _

def w836529 {τ : Type} (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ)) : MvPolynomial (Option τ) ℤ :=
  ∑ k ∈ Finset.range (W.natDegree + 1), rename some (W.coeff k * c ^ k) * X none ^ k

theorem w819596 {τ K : Type} [Field K] (y : τ → K) (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ))
    (x : K) : aeval (fun o : Option τ => o.elim x y) (w836529 c W) = W.eval₂ (aeval y).toRingHom (aeval y c * x) := by
  rw [w836529, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, aeval_rename, aeval_X, mul_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [mul_assoc]
  rfl

theorem w809582 {τ : Type} (p : MvPolynomial τ ℤ) :
    optionEquivLeft ℤ τ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w764507 {τ : Type} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)} (hc : c ≠ 0)
    (hW : W.Monic) : w836529 c W ≠ 0 := by
  intro h
  have h' := congrArg (fun R => (optionEquivLeft ℤ τ R).coeff W.natDegree) h
  simp only [w836529, map_sum, map_mul (optionEquivLeft ℤ τ), map_pow (optionEquivLeft ℤ τ),
    w809582, optionEquivLeft_X_none, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    map_zero, Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ite_true,
    hW.coeff_natDegree, one_mul] at h'
  exact pow_ne_zero _ hc h'

theorem w774905 {τ : Type} {s : ℕ} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)}
    (hc : v992012 s c) (hW : w596923 s W) : v992012 ((s + 2) ^ 2) (w836529 c W) := by
  have hd := hW.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
    have h1 := (hW.2 k).1
    have h2 : (c ^ k).totalDegree ≤ k * s := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hc.1)
    calc (rename some (W.coeff k * c ^ k) * X none ^ k).totalDegree
        ≤ (rename some (W.coeff k * c ^ k)).totalDegree + (X (none : Option τ) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ (W.coeff k).totalDegree + (c ^ k).totalDegree + k := by
          rw [totalDegree_X_pow]
          exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans (totalDegree_mul _ _)) _
      _ ≤ (s + 2) ^ 2 := by nlinarith
  · have w220495 : ∀ k ∈ Finset.range (W.natDegree + 1),
        w661807 (rename some (W.coeff k * c ^ k) * X none ^ k) ≤ 2 ^ s * 2 ^ (s * s) := by
      intro k hk
      have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
      have hX : w661807 (X (none : Option τ) ^ k : MvPolynomial _ ℤ) ≤ 1 := by
        rw [X_pow_eq_monomial]
        exact w979642 _ _
      calc w661807 (rename some (W.coeff k * c ^ k) * X none ^ k)
          ≤ w661807 (W.coeff k) * w661807 c ^ k * 1 :=
            (w366653 _ _).trans (Nat.mul_le_mul ((w402108 _ _).trans
              ((w366653 _ _).trans (Nat.mul_le_mul_left _ (w370471 _ _)))) hX)
        _ ≤ 2 ^ s * (2 ^ s) ^ s := by
            rw [mul_one]
            exact Nat.mul_le_mul (hW.2 k).2 ((Nat.pow_le_pow_left hc.2 k).trans
              (Nat.pow_le_pow_right (by positivity) hk))
        _ = 2 ^ s * 2 ^ (s * s) := by rw [← pow_mul]
    have hsum := (w396325 _ _).trans (Finset.sum_le_sum w220495)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hs : W.natDegree + 1 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self).le.trans' (by omega)
    calc w661807 (w836529 c W) ≤ (W.natDegree + 1) * (2 ^ s * 2 ^ (s * s)) := hsum
      _ ≤ 2 ^ (s + 1) * (2 ^ s * 2 ^ (s * s)) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ (s + 1 + s + s * s) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((s + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end w517305

open w517305 in
theorem w979415 : w517305 := by
  intro τ K _ y s c W x hc w924030 hW w703229 w432456
  have hc0 : c ≠ 0 := fun h => w924030 (by rw [h, map_zero])
  exact ⟨w836529 c W, w764507 hc0 hW, w774905 hc w703229, by rw [w819596, w432456]⟩

end w439130.V.w618655.v074912
