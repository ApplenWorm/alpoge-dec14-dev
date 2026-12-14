module
public import P.M81379

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open MvPolynomial

namespace w161731

variable {σ : Type}

theorem w567830 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    w526300 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold w526300
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem w802252 : w526300 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [w526300]

theorem w423254 (P : MvPolynomial σ ℤ) : w526300 (-P) = w526300 P := by
  simp [w526300, support_neg, Int.natAbs_neg]

theorem w187810 (P Q : MvPolynomial σ ℤ) : w526300 (P + Q) ≤ w526300 P + w526300 Q := by
  classical
  rw [w567830 (P + Q) (P.support ∪ Q.support) support_add,
    w567830 P (P.support ∪ Q.support) Finset.subset_union_left,
    w567830 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem w856059 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w526300 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w802252]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w187810 _ _).trans (Nat.add_le_add_left ih _)

theorem w289370 (m : σ →₀ ℕ) (c : ℤ) : w526300 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, w802252]
  · simp [w526300, support_monomial, hc]

theorem w748342 (P Q : MvPolynomial σ ℤ) : w526300 (P * Q) ≤ w526300 P * w526300 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (w856059 _ _).trans ?_
  unfold w526300
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (w856059 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, w289370, Int.natAbs_mul]

theorem w775602 : w526300 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', w289370]
  rfl

theorem w192587 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w526300 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w775602]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w748342 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem w473754 (P : MvPolynomial σ ℤ) (n : ℕ) : w526300 (P ^ n) ≤ w526300 P ^ n := by
  simpa using w192587 (Finset.range n) fun _ => P

theorem w663916 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem w585398 (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem w312832 (P : MvPolynomial σ ℤ) (i : σ) :
    w526300 (pderiv i P) ≤ P.totalDegree * w526300 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w856059 _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, w289370, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (w663916 P ha i)

variable {τ : Type}

theorem w225877 {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, v721114 X b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      w526300 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * X ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc w526300 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ w526300 (C (P.coeff d)) * w526300 (∏ i ∈ d.support, Q i ^ d i) := w748342 _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, X ^ (b * d i) := by
        rw [C_apply, w289370]
        refine Nat.mul_le_mul_left _ ((w192587 _ _).trans (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (w473754 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * X ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (Nat.mul_le_mul_left _ hsum))

theorem w819278 {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (Q : σ → MvPolynomial τ ℤ)
    (hP : v721114 X a P) (hQ : ∀ i, v721114 X b (Q i)) : v721114 X (a + a * b) (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (w225877 hX P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc w526300 (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * X ^ (a * b) :=
          (w856059 _ _).trans (Finset.sum_le_sum fun d hd => (w225877 hX P hP.1 Q hQ hd).2)
      _ = w526300 P * X ^ (a * b) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ a * X ^ (a * b) := Nat.mul_le_mul_right _ hP.2
      _ = X ^ (a + a * b) := (pow_add _ _ _).symm

end w161731

open w161731 in
theorem w633780 : w689631 := by
  intro σ X a b P P' hX
  have hX1 : 1 ≤ X := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩ hab
    exact ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right hX1 hab)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(totalDegree_neg P).le.trans h1, (w423254 P).le.trans h2⟩
  · rintro ⟨h1, h2⟩ ⟨w860464, h2'⟩
    refine ⟨(totalDegree_add _ _).trans ((max_le_max h1 w860464).trans (Nat.le_succ _)), ?_⟩
    calc w526300 (P + P') ≤ w526300 P + w526300 P' := w187810 _ _
      _ ≤ X ^ max a b + X ^ max a b :=
        Nat.add_le_add (h2.trans (Nat.pow_le_pow_right hX1 (le_max_left _ _)))
          (h2'.trans (Nat.pow_le_pow_right hX1 (le_max_right _ _)))
      _ = 2 * X ^ max a b := by ring
      _ ≤ X * X ^ max a b := Nat.mul_le_mul_right _ hX
      _ = X ^ (max a b + 1) := by ring
  · rintro ⟨h1, h2⟩ ⟨w860464, h2'⟩
    exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h1 w860464),
      (w748342 _ _).trans ((Nat.mul_le_mul h2 h2').trans_eq (pow_add _ _ _).symm)⟩
  · rintro i ⟨h1, h2⟩
    refine ⟨(w585398 P i).trans (h1.trans (by omega)), ?_⟩
    calc w526300 (pderiv i P) ≤ P.totalDegree * w526300 P := w312832 P i
      _ ≤ X ^ b * X ^ b := Nat.mul_le_mul (h1.trans (Nat.lt_pow_self hX).le) h2
      _ = X ^ (2 * b) := by ring
  · intro τ Q hP hQ
    exact w819278 hX1 P Q hP hQ

end w439130.w966260.w930355
