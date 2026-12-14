import P.M53953

noncomputable section

namespace w439130.v917244.w306963

open MvPolynomial w439130.V.w618655

variable {σ τ : Type}

section Size

def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w572046 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    w661807 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem w983077 (P Q : MvPolynomial σ ℤ) : w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w572046 (support_add (p := P) (q := Q)),
    w572046 (Finset.subset_union_left (s₂ := Q.support)),
    w572046 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem w342055 (P : MvPolynomial σ ℤ) : w661807 (-P) = w661807 P := by
  simp [w661807, support_neg, Int.natAbs_neg]

theorem w502933 (m : σ →₀ ℕ) (c : ℤ) : w661807 (monomial m c) = c.natAbs := by
  classical
  unfold w661807
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

theorem w991755 : w661807 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, w502933]; rfl

theorem w396325 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w661807 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w661807]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

theorem w366653 (P Q : MvPolynomial σ ℤ) : w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, monomial_mul_monomial]
  calc w661807 (P * Q)
      = w661807 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        rw [h]
    _ ≤ ∑ a ∈ P.support, w661807 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        w396325 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (w396325 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => w502933 _ _))
    _ = w661807 P * w661807 Q := by
        unfold w661807
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem w370471 (P : MvPolynomial σ ℤ) (k : ℕ) : w661807 (P ^ k) ≤ w661807 P ^ k := by
  induction k with
  | zero => simp [w991755]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w366653 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem w705428 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, w661807 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w991755]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (w366653 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w766518 {g e : ℕ} (b : σ) (he : e ≤ g) : v992012 g (X b ^ e : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact he, ?_⟩
  have h := w502933 (Finsupp.single b e) (1 : ℤ)
  rw [← X_pow_eq_monomial] at h
  change w661807 _ ≤ _
  rw [h]
  exact Nat.one_le_two_pow

theorem w721313 {g : ℕ} (a : σ) (hg : 1 ≤ g) : v992012 g (X a : MvPolynomial σ ℤ) := by
  simpa using w766518 (g := g) a hg

theorem w543855 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (φ : σ → MvPolynomial τ ℤ)
    (hφ : ∀ a, φ a = 0 ∨ ∃ l, φ a = X l) : v992012 g (bind₁ φ P) := by
  have h1 : ∀ a, (φ a).totalDegree ≤ 1 ∧ w661807 (φ a) ≤ 1 := fun a => by
    rcases hφ a with h | ⟨l, h⟩ <;> rw [h]
    · simp [w661807]
    · refine ⟨(totalDegree_X l).le, ?_⟩
      show w661807 (monomial (Finsupp.single l 1) (1 : ℤ)) ≤ 1
      rw [w502933]
      simp
  have hm : ∀ m ∈ P.support, (bind₁ φ (monomial m (P.coeff m))).totalDegree ≤ g ∧
      w661807 (bind₁ φ (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs := by
    intro m hm
    rw [bind₁_monomial]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans (le_trans ?_ ((le_totalDegree hm).trans hP.1))
      rw [Finsupp.sum]
      exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (h1 i).1).trans_eq (mul_one _))
    · refine (w366653 _ _).trans ?_
      rw [C_apply, w502933]
      refine le_trans (Nat.mul_le_mul_left _ ((w705428 _ _).trans
        (Finset.prod_le_one fun i _ =>
          (w370471 _ _).trans (pow_le_one₀ (Nat.zero_le _) (h1 i).2)))) (by rw [mul_one])
  have hsum : bind₁ φ P = ∑ m ∈ P.support, bind₁ φ (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm' => (hm m hm').1), ?_⟩
  change w661807 _ ≤ _
  exact ((w396325 _ _).trans (Finset.sum_le_sum fun m hm' => (hm m hm').2)).trans hP.2

theorem w923718 {g : ℕ} {A B : MvPolynomial σ ℤ} (hA : v992012 g A) (hB : v992012 g B) (l : σ) :
    v992012 (g + 1) (X l * B - A) := by
  have hneg : -A = C (-1) * A := by simp
  rw [sub_eq_add_neg, hneg]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_)), ?_⟩
  · rw [totalDegree_X]; have := hB.1; omega
  · rw [totalDegree_C]; have := hA.1; omega
  · change w661807 _ ≤ _
    rw [← hneg]
    refine (w983077 _ _).trans ?_
    rw [w342055]
    have hX : w661807 (X l * B) ≤ w661807 B := by
      refine (w366653 _ _).trans ?_
      show w661807 (monomial (Finsupp.single l 1) (1 : ℤ)) * _ ≤ _
      rw [w502933]
      simp
    have hA2 : w661807 A ≤ 2 ^ g := hA.2
    have w347809 : w661807 B ≤ 2 ^ g := hB.2
    rw [pow_succ]
    omega

end Size

end w439130.v917244.w306963
