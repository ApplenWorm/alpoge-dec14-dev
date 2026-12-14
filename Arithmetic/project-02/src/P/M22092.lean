import P.M83051
import P.M50120

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w402557 (hM : w458836) (hA : w290944) (P : w877358 k F) {a b : F}
    (ha : a ≠ 0) (hb : P.v494659 (P.v121985 a + 1) b) : a + b ≠ 0 ∧ P.v121985 (a + b) = P.v121985 a := by
  have w112245 : P.v494659 (P.v121985 a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (P.w826404 (by omega) hb)
  have w713276 : a + b ≠ 0 := by
    intro h0
    have hb' : b = -a := eq_neg_of_add_eq_zero_right h0
    rw [hb'] at hb
    rcases hb with h | h
    · exact ha (neg_eq_zero.mp h)
    · rw [P.v755959 hM] at h
      omega
  refine ⟨w713276, le_antisymm ?_ ((P.w428718 w713276).mp w112245)⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : P.v494659 (P.v121985 a + 1) (a + b) := Or.inr (by omega)
  have h2 := P.w305260 hM hA h1 hb
  rw [add_sub_cancel_right] at h2
  rcases h2 with h | h
  · exact ha h
  · omega

private theorem w225676 (hU : w676008) (hM : w458836) (hA : w290944)
    (S : Finset (w877358 k F)) (P : w877358 k F) (hP : P ∈ S) (m : ℕ) :
    ∃ z : F, P.v494659 m (z - 1) ∧ ∀ Q ∈ S, Q ≠ P → Q.v494659 m z := by
  obtain ⟨u, hu0, w734126, w565316⟩ := hU k F S P hP
  have hw0 : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu0
  have w780938 : ((m + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * P.v121985 u := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P.v121985 u by omega)
      (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
    simpa using this
  have h1P := w402557 hM hA P (one_ne_zero : (1 : F) ≠ 0)
    (b := u ^ (m + 1)) (Or.inr (by rw [P.v976526 hM, P.v182947 hM hu0]; omega))
  rw [P.v976526 hM] at h1P
  refine ⟨1 / (1 + u ^ (m + 1)), ?_, ?_⟩
  · have he : 1 / (1 + u ^ (m + 1)) - 1 = -u ^ (m + 1) / (1 + u ^ (m + 1)) := by
      rw [div_sub_one h1P.1]
      ring
    rw [he]
    refine Or.inr ?_
    rw [P.w620740 hM (neg_ne_zero.mpr hw0) h1P.1, P.v755959 hM, h1P.2, P.v182947 hM hu0]
    push_cast at w780938 ⊢
    omega
  · intro Q hQ hQP
    have w710219 : ((m + 1 : ℕ) : ℤ) * Q.v121985 u ≤ -((m + 1 : ℕ) : ℤ) := by
      have := mul_le_mul_of_nonneg_left (show Q.v121985 u ≤ -1 by have := w565316 Q hQ hQP; omega)
        (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
      simpa using this
    have w042527 := w402557 hM hA Q hw0 (b := 1)
      (Or.inr (by rw [Q.v976526 hM, Q.v182947 hM hu0]; omega))
    rw [add_comm] at w042527
    refine Or.inr ?_
    rw [Q.w620740 hM one_ne_zero w042527.1, Q.v976526 hM, w042527.2, Q.v182947 hM hu0]
    push_cast at w710219 ⊢
    omega

theorem w897900 : w182530 := by
  intro hU hM hA _ _ _ k F _ _ _ _ S h n
  let m : ℕ := ∑ P ∈ S, ∑ Q ∈ S, (n P - P.v121985 (h Q)).natAbs
  have hm : ∀ P ∈ S, ∀ Q ∈ S, n P ≤ (m : ℤ) + P.v121985 (h Q) := by
    intro P hP Q hQ
    have h1 : (n P - P.v121985 (h Q)).natAbs ≤ ∑ Q' ∈ S, (n P - P.v121985 (h Q')).natAbs :=
      Finset.single_le_sum (f := fun Q' => (n P - P.v121985 (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hQ
    have h2 : ∑ Q' ∈ S, (n P - P.v121985 (h Q')).natAbs ≤ m :=
      Finset.single_le_sum (f := fun P' => ∑ Q' ∈ S, (n P' - P'.v121985 (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hP
    have h3 : ((n P - P.v121985 (h Q)).natAbs : ℤ) ≤ m := by exact_mod_cast h1.trans h2
    have h4 : n P - P.v121985 (h Q) ≤ ((n P - P.v121985 (h Q)).natAbs : ℤ) := Int.le_natAbs
    linarith
  choose! z w922698 hz2 using fun P (hP : P ∈ S) => w225676 hU hM hA S P hP m
  refine ⟨∑ Q ∈ S, z Q * h Q, fun P hP => ?_⟩
  have hsum : ∑ Q ∈ S, z Q * h Q - h P =
      ∑ Q ∈ S, (z Q - if Q = P then 1 else 0) * h Q := by
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul, hP]
  rw [hsum]
  refine P.w479887 hA S _ _ (fun Q hQ => ?_)
  have w500641 : P.v494659 m (z Q - if Q = P then 1 else 0) := by
    split_ifs with hQP
    · subst hQP
      exact w922698 Q hQ
    · simpa using hz2 Q hQ P hP (Ne.symm hQP)
  exact P.w826404 (hm P hP Q hQ) (P.w058150 hM w500641 (Or.inr le_rfl))

end w439130.w902588
