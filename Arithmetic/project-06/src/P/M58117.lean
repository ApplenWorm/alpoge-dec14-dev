module
public import P.M20204

@[expose] public section

noncomputable section
namespace w439130.V.w121505.w272880
open MvPolynomial w439130.w966260.w930355 w439130.V.w121505.w997786
open Fintype (card)

theorem w187810 {σ : Type} (P Q : MvPolynomial σ ℤ) : w526300 (P + Q) ≤ w526300 P + w526300 Q := by
  classical
  unfold w526300
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

theorem w669383 {σ : Type} (i : σ) : w526300 (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold w526300
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

theorem w423254 {σ : Type} (P : MvPolynomial σ ℤ) : w526300 (-P) = w526300 P := by
  unfold w526300
  rw [MvPolynomial.support_neg]
  simp only [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem w912487 {σ : Type} (i j : σ) : w526300 (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold w526300
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

theorem w424159 {ι : Type} [Fintype ι] : w526300 (∑ i, X i : MvPolynomial ι ℤ) ≤ card ι := by
  classical
  have key : ∀ s : Finset ι, w526300 (∑ i ∈ s, X i : MvPolynomial ι ℤ) ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [w526300]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have := w187810 (X i) (∑ i ∈ s, X i)
      rw [w669383] at this
      omega
  simpa using key Finset.univ

theorem v986156 (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)

theorem w358252 {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (w795580 : P.totalDegree ≤ b)
    (hnorm : w526300 P ≤ b) : v721114 X b P :=
  ⟨w795580, hnorm.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))⟩

theorem w920146 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b') (hP : v721114 X b P) :
    v721114 X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

variable {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ}

theorem w594278 {L' k k' : ℕ} (h : 𝒢.w131981 a X L k) (hL : L ≤ L') (hk : L' + w353121 a k' ≤ L + w353121 a k) :
    𝒢.w131981 a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (w920146 (by have := h.2.2.1; omega) (w666759 hk) hs)⟩

variable [CharZero F]

theorem w888360 (hR : w311652) (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (t : ι → 𝒢.K) (ht : ∀ i, 𝒢.w799124 X L (t i)) : 𝒢.w799124 X (L + w353121 a 1) (∑ i, t i) := by
  classical
  have h := (hR F 𝒢 a X L).2.2.2.1 ι t (∑ i, MvPolynomial.X i) hs w073567 hX (hι.trans (Nat.lt_two_pow_self).le) ht
    (w358252 hX ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by
      rw [MvPolynomial.totalDegree_X]; have := w366709 L; omega))
      (w424159.trans (hι.trans (w073567.trans (v986156 L)))))
  simpa [map_sum, MvPolynomial.aeval_X] using h

theorem w297145 (hR : w311652) (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) ℤ) (w795580 : P.totalDegree ≤ 2) (hnorm : w526300 P ≤ 2) {x y : 𝒢.K} (hx : 𝒢.w799124 X L x)
    (hy : 𝒢.w799124 X L y) : 𝒢.w799124 X (L + w353121 a 1) (aeval ![x, y] P) :=
  (hR F 𝒢 a X L).2.2.2.1 (Fin 2) ![x, y] P hs w073567 hX
    (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha) (fun l => by fin_cases l <;> assumption)
    (w358252 hX (w795580.trans (w366709 L)) (hnorm.trans (w366709 L)))

theorem w708941 (hR : w311652) (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.w799124 X L x) (hy : 𝒢.w799124 X L y) : 𝒢.w799124 X (L + w353121 a 1) (x - y) := by
  have h := w297145 hR hs w073567 hX ha (MvPolynomial.X 0 + -MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_neg]))
    ((w187810 _ _).trans (by simp [w669383, w423254])) hx hy
  simpa [sub_eq_add_neg] using h

theorem w919850 (hR : w311652) (hs : 𝒢.s ≤ a) (w073567 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.w799124 X L x) (hy : 𝒢.w799124 X L y) : 𝒢.w799124 X (L + w353121 a 1) (x * y) := by
  have h := w297145 hR hs w073567 hX ha (MvPolynomial.X 0 * MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])) (by rw [w912487]; omega)
    hx hy
  simpa using h

end w439130.V.w121505.w272880
