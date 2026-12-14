import P.M21367

open scoped BigOperators
noncomputable section
namespace w439130.Flat.One.w522807
open MvPolynomial v896959 w439130.w000119 w439130.w000119.v692232

theorem w174030 {r : ℕ} (f : v943885 r) : f.e ≤ r ^ 2 := by
  obtain ⟨j, _ | i⟩ := f
  · exact Nat.le_self_pow two_ne_zero r
  · exact i.2

theorem w821841 {r : ℕ} (q : w667447 r) : 0 < v668546 r q ∧ v668546 r q ≤ 12 * r ^ 2 + 9 := by
  have h := Nat.le_self_pow two_ne_zero r
  rcases q with i | ⟨⟨j, _ | i⟩, s⟩
  · exact ⟨one_pos, by show 1 ≤ _; omega⟩
  · fin_cases s
    · show 0 < 1 ∧ 1 ≤ _; omega
    · show 0 < 2 ∧ 2 ≤ _; omega
    · show 0 < r + 1 ∧ r + 1 ≤ _; omega
  · have := i.2
    fin_cases s
    · show 0 < 4 ∧ 4 ≤ _; omega
    · show 0 < 8 * ((i : ℕ) + 1) + 9 ∧ 8 * ((i : ℕ) + 1) + 9 ≤ _; omega
    · show 0 < 12 * ((i : ℕ) + 1) + 8 ∧ 12 * ((i : ℕ) + 1) + 8 ≤ _; omega

theorem w849280 (t : ℕ) : 324 ≤ w484530 t ^ 2 ∧
    w355979 (w671148 3 (v563674 t)) * v563674 t ≤ v258190 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) ∧
    v258190 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) ≤ w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) ∧
    1 ≤ w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) ∧
    20 * w484530 t ^ 2 * w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) ≤ v838020 t := by
  refine ⟨Nat.pow_le_pow_left (show 18 ≤ w484530 t by unfold w484530 w265872; omega) 2,
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ two_pos) (Nat.le_add_right _ _), Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    ?_, Nat.le_add_right _ _⟩
  unfold w839360 v258190 w355979 w697493
  exact Nat.succ_le_of_lt (by positivity)

theorem w237948 (t : ℕ) : 20 * w484530 t ^ 2 ≤ v838020 t :=
  (Nat.le_mul_of_pos_right _ (w849280 t).2.2.2.1).trans (w849280 t).2.2.2.2

theorem w112956 (t : ℕ) (q : w667447 (w484530 t)) : 0 < v668546 (w484530 t) q ∧ v668546 (w484530 t) q ≤ v838020 t := by
  have h₁ := w821841 q
  have h₂ := w237948 t
  have h₃ := (w849280 t).1
  omega

theorem w395192 (t : ℕ) : w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) ≤ v838020 t :=
  (Nat.le_mul_of_pos_left _ (by have := (w849280 t).1; omega)).trans (w849280 t).2.2.2.2

theorem w152924 (t : ℕ) (f : v943885 (w484530 t)) : f.w464261 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) ≤ v838020 t := by
  obtain ⟨-, h₁, h₂, -, h₃⟩ := w849280 t
  refine ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (w174030 f)))))).trans (le_trans ?_ h₃)
  rw [mul_left_comm]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) (h₁.trans h₂)

private theorem w234313 {ι : Type} (s a : ι →₀ ℕ) {c : ℤ} (hc : |c| ≤ 1) : |(monomial s c).coeff a| ≤ 1 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · simp

theorem w329805 (t : ℕ) (q : w667447 (w484530 t)) {n : ℕ} (hn : n ≤ v838020 t) :
    w232148 (v838020 t) (v668546 (w484530 t)) (X q ^ n) (n * v668546 (w484530 t) q) := by
  refine ⟨(totalDegree_X_pow q n).trans_le hn, fun a => ?_, (isWeightedHomogeneous_X ℤ _ q).pow n, ?_⟩
  · rw [X_pow_eq_monomial]
    exact (w234313 _ a (by simp)).trans (one_le_pow₀ one_le_two)
  · rw [sq]
    exact Nat.mul_le_mul hn (w112956 t q).2

theorem w351943 (t : ℕ) (f : v943885 (w484530 t)) :
    w232148 (v838020 t) (v668546 (w484530 t)) f.v748800 (f.v668546 2 + 1) := by
  have h₁ := w237948 t
  have h₂ := (w849280 t).1
  have h₃ := w174030 f
  have h₄ : f.v668546 2 ≤ 12 * w484530 t ^ 2 + 9 := (w821841 (.inr (f, 2))).2
  have hw : f.e * f.v668546 0 + f.v668546 1 = f.v668546 2 + 1 := by
    obtain ⟨j, _ | i⟩ := f
    · show w484530 t * 1 + 2 = w484530 t + 1 + 1
      omega
    · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
      omega
  have hrel : f.v748800 = monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 1) 1) 1 +
      monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 0) 1) (-v485831 f.1) +
      monomial (Finsupp.single (.inr (f, 0)) f.e + Finsupp.single (.inr (f, 1)) 1) (-1) := by
    simp only [v943885.v748800, v532100, monomial_single_add, ← C_mul_X_pow_eq_monomial, map_neg, map_one, eq_intCast,
      Int.cast_one]
    ring
  have w432456 : |-v485831 f.1| ≤ 1 := by
    generalize f.1 = j
    fin_cases j <;> simp [v485831]
  have w795580 : ∀ (x y : w667447 (w484530 t)) (i : ℕ) (c : ℤ), i + 1 ≤ v838020 t →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).totalDegree ≤ v838020 t := fun x y i c h =>
    (totalDegree_monomial_le _ _).trans (by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      exact h)
  have hhom : ∀ (x y : w667447 (w484530 t)) (i : ℕ) (c : ℤ), i * v668546 (w484530 t) x + v668546 (w484530 t) y = f.v668546 2 + 1 →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).IsWeightedHomogeneous (v668546 (w484530 t)) (f.v668546 2 + 1) :=
    fun x y i c h => isWeightedHomogeneous_monomial _ _ _ (by
      rw [map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, one_smul, h])
  rw [hrel]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (w795580 _ _ _ _ (by omega)) (w795580 _ _ _ _ (by omega)))) (w795580 _ _ _ _ (by omega))), fun a => ?_,
    ((hhom _ _ _ _ (by rw [one_mul]; rfl)).add (hhom _ _ _ _ (by rw [one_mul]; rfl))).add (hhom _ _ _ _ hw),
    le_trans (by omega) (Nat.le_self_pow two_ne_zero _)⟩
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (w234313 _ a (by simp))
    (w234313 _ a w432456)) (w234313 _ a (by simp))).trans ?_)
  exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 2 ≤ v838020 t by omega))

end w439130.Flat.One.w522807
