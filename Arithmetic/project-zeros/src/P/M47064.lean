module
public import P.M83858
public import Mathlib

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace w920300.Filter.w979706

open w920300.Filter

private lemma w694643 : la 2 = 2 / 5 := by
  have h : v599770 2 * A 2 = (2 / 5 : ℝ) ^ 2 := by norm_num [v599770, A]
  rw [la, h, Real.sqrt_sq (by norm_num)]

private lemma v536934 : 0 ≤ det := by norm_num [det, w181017, w416749, w302917]

private def v266293 : ℝ := Real.sqrt det / la 2

private lemma w106285 : v266293 ^ 2 = 1 / 5 := by
  rw [v266293, div_pow, Real.sq_sqrt v536934, w694643]; norm_num [det, w181017, w416749, w302917]

private lemma v394975 : 0 ≤ v266293 := by
  rw [v266293, w694643]; positivity

private lemma w834822 : v266293 ≤ 1 := by
  nlinarith [w106285, v394975]

private lemma w054488 : v514491 2 = C (2 / 5 : ℝ) * (X + C (3 / 2)) := by
  show C (w416749 / la 2) + C (w302917 / la 2) * X = _
  have h1 : w416749 / la 2 = 2 / 5 * (3 / 2) := by rw [w694643]; norm_num [w416749]
  have h2 : w302917 / la 2 = 2 / 5 := by rw [w694643]; norm_num [w302917]
  rw [h1, h2, C_mul]; ring

private lemma w806910 : v056575 2 = C v266293 := rfl

private def w609329 (r l : ℕ) : ℝ :=
  Real.sqrt (r.choose l : ℝ) * (2 / 5) ^ (r - l) * v266293 ^ l

private lemma w585572 (r l : ℕ) :
    C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * v514491 2 ^ (r - l) * v056575 2 ^ l =
      C (w609329 r l) * (X + C (3 / 2 : ℝ)) ^ (r - l) := by
  rw [w054488, w806910, mul_pow, w609329]
  simp only [map_mul, map_pow]
  ring

private lemma w675475 (r : ℕ) (k l : Fin (r + 1)) :
    w056814 r 2 k l = w609329 r (l : ℕ) *
      ((3 / 2 : ℝ) ^ (r - (l : ℕ) - (k : ℕ)) * ((r - (l : ℕ)).choose (k : ℕ) : ℝ)) := by
  show (C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * v514491 2 ^ (r - (l : ℕ)) * v056575 2 ^ (l : ℕ)).coeff k = _
  rw [w585572, coeff_C_mul, coeff_X_add_C_pow]

private lemma w566727 {n r : ℕ} (h : n ≤ r) (k : ℕ) : (n.choose k : ℝ) ≤ 2 ^ r := by
  exact_mod_cast (Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma w320286 (r : ℕ) (k l : Fin (r + 1)) : |w056814 r 2 k l| ≤ 4 ^ r := by
  have hs0 := v394975
  have h1 : Real.sqrt (r.choose (l : ℕ) : ℝ) ≤ 2 ^ r := by
    have hC := w566727 (le_refl r) (l : ℕ)
    have hp : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    calc Real.sqrt (r.choose (l : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ r) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 ^ r := Real.sqrt_sq (by positivity)
  have h2 : (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ)) ≤ 1 := by
    calc (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ))
        ≤ (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
            (by positivity)
      _ = (3 / 5) ^ (r - (l : ℕ)) := by rw [← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : v266293 ^ (l : ℕ) ≤ 1 := pow_le_one₀ hs0 w834822
  have h4 := w566727 (Nat.sub_le r (l : ℕ)) (k : ℕ)
  rw [w675475, abs_of_nonneg (by unfold w609329; positivity)]
  calc w609329 r (l : ℕ) *
        ((3 / 2 : ℝ) ^ (r - (l : ℕ) - (k : ℕ)) * ((r - (l : ℕ)).choose (k : ℕ) : ℝ))
      = Real.sqrt (r.choose (l : ℕ) : ℝ) *
          ((2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ))) * v266293 ^ (l : ℕ) *
          ((r - (l : ℕ)).choose (k : ℕ) : ℝ) := by unfold w609329; ring
    _ ≤ 2 ^ r * 1 * 1 * 2 ^ r := by gcongr
    _ = 4 ^ r := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

private lemma w686715 (r : ℕ) : ((r : ℝ) + 1) ^ 2 ≤ 4 ^ r := by
  have h : (r : ℝ) + 1 ≤ 2 ^ r := by
    induction r with
    | zero => norm_num
    | succ n ih =>
      push_cast
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
      rw [pow_succ]; linarith
  calc ((r : ℝ) + 1) ^ 2 ≤ (2 ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma w910091 (r : ℕ) (f : Fin (r + 1) → ℝ) :
    (∑ i, |f i|) ^ 2 ≤ ((r : ℝ) + 1) * ∑ i, f i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |f i|)
  simpa [sq_abs] using this

private lemma w083236 (r : ℕ) (g : Fin (r + 1) → ℝ) :
    ∑ k, (w056814 r 2 *ᵥ g) k ^ 2 ≤ 64 ^ r * ∑ l, g l ^ 2 := by
  have w908846 : ∀ k, (w056814 r 2 *ᵥ g) k ^ 2 ≤ 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) := by
    intro k
    have h1 : |(w056814 r 2 *ᵥ g) k| ≤ 4 ^ r * ∑ l, |g l| := by
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ l, w056814 r 2 k l * g l| ≤ ∑ l, |w056814 r 2 k l * g l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l, 4 ^ r * |g l| := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (w320286 r k l) (abs_nonneg _)
        _ = 4 ^ r * ∑ l, |g l| := by rw [Finset.mul_sum]
    calc (w056814 r 2 *ᵥ g) k ^ 2 = |(w056814 r 2 *ᵥ g) k| ^ 2 := (sq_abs _).symm
      _ ≤ (4 ^ r * ∑ l, |g l|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 16 ^ r * (∑ l, |g l|) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      _ ≤ 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) :=
          mul_le_mul_of_nonneg_left (w910091 r g) (by positivity)
  have hg : 0 ≤ ∑ l, g l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ k, (w056814 r 2 *ᵥ g) k ^ 2
      ≤ ∑ _k : Fin (r + 1), 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) :=
        Finset.sum_le_sum fun k _ => w908846 k
    _ = ((r : ℝ) + 1) ^ 2 * 16 ^ r * ∑ l, g l ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 ^ r * 16 ^ r * ∑ l, g l ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w686715 r) (by positivity)) hg
    _ = 64 ^ r * ∑ l, g l ^ 2 := by rw [← mul_pow]; norm_num

private def w110439 (r : ℕ) (g : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (r + 1), C (g l * w609329 r l) * (X + C (3 / 2 : ℝ)) ^ (r - (l : ℕ))

private def w817437 (r : ℕ) (g : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (r + 1), C (g l * w609329 r l) * X ^ (r - (l : ℕ))

private lemma w605390 (r : ℕ) (g : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    (w110439 r g).coeff k = (w056814 r 2 *ᵥ g) k := by
  simp only [w110439, Matrix.mulVec, dotProduct, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow, w675475]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma w340424 (r : ℕ) (g : Fin (r + 1) → ℝ) :
    (w110439 r g).natDegree < r + 1 := by
  have : (w110439 r g).natDegree ≤ r := by
    apply natDegree_sum_le_of_forall_le
    intro l _
    calc _ ≤ ((X + C (3 / 2 : ℝ)) ^ (r - (l : ℕ))).natDegree := natDegree_C_mul_le _ _
      _ ≤ (r - (l : ℕ)) * (X + C (3 / 2 : ℝ)).natDegree := natDegree_pow_le
      _ ≤ r := by rw [natDegree_X_add_C]; omega
  omega

private lemma w411948 (r : ℕ) (g : Fin (r + 1) → ℝ) :
    (w110439 r g).comp (X - C (3 / 2)) = w817437 r g := by
  have h : w110439 r g = (w817437 r g).comp (X + C (3 / 2)) := by
    simp [w110439, w817437, sum_comp]
  rw [h, comp_assoc]
  simp

private lemma w085853 (r : ℕ) (g : Fin (r + 1) → ℝ) (l : Fin (r + 1)) :
    (w817437 r g).coeff (r - (l : ℕ)) = g l * w609329 r l := by
  simp only [w817437, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have : r - (l : ℕ) ≠ r - (b : ℕ) := by
      have := l.isLt; have := b.isLt; have := Fin.val_ne_of_ne hb; omega
    simp [this]
  · simp

private lemma w216292 {r k : ℕ} (hk : k ≤ r) (m : ℕ) :
    |(-(3 / 2 : ℝ)) ^ (k - m) * (k.choose m : ℝ)| ≤ 3 ^ r := by
  rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), Nat.abs_cast]
  have h1 : (3 / 2 : ℝ) ^ (k - m) ≤ (3 / 2) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := w566727 hk m
  calc (3 / 2 : ℝ) ^ (k - m) * (k.choose m : ℝ) ≤ (3 / 2) ^ r * 2 ^ r := by gcongr
    _ = 3 ^ r := by rw [← mul_pow]; norm_num

private lemma w074961 (r : ℕ) (g : Fin (r + 1) → ℝ) (m : ℕ) :
    |((w110439 r g).comp (X - C (3 / 2))).coeff m| ≤ 3 ^ r * ∑ k, |(w056814 r 2 *ᵥ g) k| := by
  rw [comp, eval₂_eq_sum_range' C (w340424 r g), finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [coeff_C_mul, abs_mul, w605390, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (w216292 (Nat.lt_succ_iff.mp k.isLt) m)
    (abs_nonneg _)

private lemma w037479 (r l : ℕ) (hl : l ≤ r) : (4 / 25 : ℝ) ^ r ≤ w609329 r l ^ 2 := by
  have hc : (1 : ℝ) ≤ (r.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have e1 : ((2 / 5 : ℝ) ^ (r - l)) ^ 2 = (4 / 25) ^ (r - l) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (v266293 ^ l) ^ 2 = (1 / 5) ^ l := by rw [← pow_mul, mul_comm, pow_mul, w106285]
  have h : w609329 r l ^ 2 = (r.choose l : ℝ) * (4 / 25) ^ (r - l) * (1 / 5) ^ l := by
    rw [w609329, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), e1, e2]
  rw [h]
  calc (4 / 25 : ℝ) ^ r = 1 * (4 / 25) ^ (r - l) * (4 / 25) ^ l := by
        rw [one_mul, ← pow_add, Nat.sub_add_cancel hl]
    _ ≤ (r.choose l : ℝ) * (4 / 25) ^ (r - l) * (1 / 5) ^ l :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
          (pow_le_pow_left₀ (by norm_num) (by norm_num) l) (by positivity) (by positivity)

private lemma w123541 (r : ℕ) (g : Fin (r + 1) → ℝ) :
    ∑ l, g l ^ 2 ≤ 225 ^ r * ∑ k, (w056814 r 2 *ᵥ g) k ^ 2 := by
  have hY : 0 ≤ ∑ k, (w056814 r 2 *ᵥ g) k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcol : ∀ l : Fin (r + 1),
      g l ^ 2 ≤ (25 / 4) ^ r * 9 ^ r * (((r : ℝ) + 1) * ∑ k, (w056814 r 2 *ᵥ g) k ^ 2) := by
    intro l
    have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
    have h1 : |g l * w609329 r l| ≤ 3 ^ r * ∑ k, |(w056814 r 2 *ᵥ g) k| := by
      rw [← w085853, ← w411948]; exact w074961 r g _
    have h2 : (g l * w609329 r l) ^ 2 ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (w056814 r 2 *ᵥ g) k ^ 2) := by
      calc (g l * w609329 r l) ^ 2 = |g l * w609329 r l| ^ 2 := (sq_abs _).symm
        _ ≤ (3 ^ r * ∑ k, |(w056814 r 2 *ᵥ g) k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 9 ^ r * (∑ k, |(w056814 r 2 *ᵥ g) k|) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (w910091 r _) (by positivity)
    have h4 : g l ^ 2 * (4 / 25) ^ r ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (w056814 r 2 *ᵥ g) k ^ 2) :=
      (mul_le_mul_of_nonneg_left (w037479 r l hl) (sq_nonneg _)).trans
        (by rw [← mul_pow]; exact h2)
    calc g l ^ 2 = g l ^ 2 * (4 / 25) ^ r * (25 / 4) ^ r := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (w056814 r 2 *ᵥ g) k ^ 2) * (25 / 4) ^ r :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  calc ∑ l, g l ^ 2
      ≤ ∑ _l : Fin (r + 1), (25 / 4) ^ r * 9 ^ r * (((r : ℝ) + 1) * ∑ k, (w056814 r 2 *ᵥ g) k ^ 2) :=
        Finset.sum_le_sum fun l _ => hcol l
    _ = ((r : ℝ) + 1) ^ 2 * ((25 / 4) ^ r * 9 ^ r) * ∑ k, (w056814 r 2 *ᵥ g) k ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 ^ r * ((25 / 4) ^ r * 9 ^ r) * ∑ k, (w056814 r 2 *ᵥ g) k ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w686715 r) (by positivity)) hY
    _ = 225 ^ r * ∑ k, (w056814 r 2 *ᵥ g) k ^ 2 := by rw [← mul_pow, ← mul_pow]; norm_num

theorem w548472 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (g : Fin (r + 1) → ℝ),
    ∑ k, (w056814 r 2 *ᵥ g) k ^ 2 ≤ K ^ r * ∑ l, g l ^ 2 ∧
      ∑ l, g l ^ 2 ≤ K ^ r * ∑ k, (w056814 r 2 *ᵥ g) k ^ 2 := by
  refine ⟨1000, by norm_num, fun r g => ⟨?_, ?_⟩⟩
  · exact (w083236 r g).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · exact (w123541 r g).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end w920300.Filter.w979706
