import P.M15767
set_option autoImplicit false

noncomputable section
namespace w228282.w954241
open Matrix Complex w810138 w810138.w994896 w810138.w527224 w810138.w954241
variable {g r N : ℕ}

abbrev w530770 (g r : ℕ) : w613553 g → w613553 (g + r) := Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem w522753 : Function.Injective (w530770 g r) := Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩
theorem w991100 (i : w613553 g) (j : Fin r) : w530770 g r i ≠ .inl (Fin.natAdd g j) ∧ w530770 g r i ≠ .inr (Fin.natAdd g j) := by
  rcases i with i | i <;> simp [Fin.ext_iff] <;> omega
theorem w806602 (x : w613553 (g + r)) : (∃ i, x = w530770 g r i) ∨ (∃ j, x = .inl (Fin.natAdd g j)) ∨ ∃ j, x = .inr (Fin.natAdd g j) := by
  rcases x with x | x <;> induction x using Fin.addCases
  exacts [.inl ⟨.inl _, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inl ⟨.inr _, rfl⟩, .inr (.inr ⟨_, rfl⟩)]
theorem w132729 (c : ℂ) {a : v574918 (g + r)} (e : v665522 a = 0) : v665522 (c • w684624 a) = 0 :=
  funext fun j => mul_eq_zero_of_right c (Int.cast_eq_zero.2 (congrFun e j))
theorem w219278 (T : w300491 (g + r)) {a : v574918 (g + r)} (e : v665522 a = 0) (N : ℚ) : w782478 T ((N : ℂ)⁻¹ • w684624 a) =
    w456816 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) fun i => ((w462872 a i : ℤ) : ℚ) / N := by
  rw [w447723, w049267 _ (w132729 _ e)]; rfl
theorem w699523 (T : w300491 (g + r)) (c : ℂ) (a : v574918 (g + r)) (j : Fin r) : w782478 T (c • w684624 (a + Pi.single (.inl (Fin.natAdd g j)) 1)) =
    ex (c * c * v657442 (Pi.single (.inl (Fin.natAdd g j)) 1) a / 2) * w782478 T (c • w684624 a) := by
  rw [map_add, smul_add, w009028 T _ (n := 0) ?_ (w132729 _ (a := Pi.single _ 1) (funext fun i => by simp)), w201544, w163786,
    w060525, show v458770 (0 : v574918 g) = 0 by simp [v458770], Int.cast_zero, zero_div, zero_add, mul_assoc]
  funext i
  simp [w252276, (w991100 i j).1]
theorem w019143 (T : w300491 (g + r)) (h0 : 0 < N) {a b : v574918 (g + r)} (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : v665522 a = v665522 b) :
    w782478 T ((N : ℂ)⁻¹ • w684624 a) = w782478 T ((N : ℂ)⁻¹ • w684624 b) := by
  choose n hn using d
  have hc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have m0 : v665522 n = 0 := funext fun j => (mul_eq_zero.1 ((hn (.inr (Fin.natAdd g j))).symm.trans
    (sub_eq_zero.2 (congrFun e j)))).resolve_left (Int.natCast_ne_zero.2 (by positivity))
  obtain rfl : a = b + (N : ℤ) • (2 * N : ℤ) • n := funext fun i => by
    have := hn i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this
    linear_combination this
  rw [map_add, w959317, smul_add, Int.cast_natCast, inv_smul_smul₀ hc, w959317,
    w009028 T _ (n := (2 * N : ℤ) • w462872 n) ?_ (w132729 _ m0), w163786, w201544, w060525,
    w001669 (b := 0) (2 * N ^ 2 * v458770 (w462872 n) + v657442 n b), w287139, one_mul]
  · simp only [v458770, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 * N : ℤ) _ (2 * N), ← Finset.mul_sum]
    push_cast; field_simp; ring
  · exact (w959317 _ _).symm
section
variable {A : v460876 (g + r) ℤ}
theorem w482830 (h : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (y : v574918 (g + r)) :
    v665522 (A *ᵥ y) = v665522 y := funext fun j => (congrArg (· ⬝ᵥ y) (h j)).trans (single_one_dotProduct _ _)
theorem w542992 {y : v574918 (g + r)} (h1 : v641011 y = 0) (h2 : v665522 y = 0) : w462872 (A *ᵥ y) = A.submatrix (w530770 g r) (w530770 g r) *ᵥ w462872 y :=
  funext fun i => (Fintype.sum_of_injective _ w522753 _ _ (fun x h => mul_eq_zero_of_right _ (by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ := w806602 x
    exacts [(h ⟨i, rfl⟩).elim, congrFun h1 j, congrFun h2 j])) fun _ => rfl).symm
theorem w647270 {G : ℕ} (γ : w467740 G) {j : Fin G} (h : γ.1 *ᵥ Pi.single (.inl j) 1 = Pi.single (.inl j) 1) :
    γ.1 (.inr j) = Pi.single (.inr j) 1 := by
  have a : Pi.single (.inl j) 1 ᵥ* J (Fin G) ℤ = -Pi.single (.inr j) 1 := by
    rw [single_one_vecMul]; ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  have := congrArg (Pi.single (.inl j) 1 ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [← vecMul_vecMul] at this
  rwa [vecMul_transpose, h, a, neg_vecMul, single_one_vecMul, neg_inj] at this
def w408743 (N : ℕ) (A : v460876 (g + r) ℤ) : Prop := ∀ i x, (∀ j, x ≠ .inl (Fin.natAdd g j)) → (N : ℤ) ∣ (A - 1) i x
theorem v345744 {s : ℤ} (h1 : w217070 N (A.submatrix (w530770 g r) (w530770 g r)) 1)
    (h2 : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h3 : ∀ j, A *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h4 : w217070 N (Aᵀ * J (Fin (g + r)) ℤ * A) (s • J (Fin (g + r)) ℤ)) : w408743 N A := by
  intro i x hx
  simp only [mulVec_single_one] at h3
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := w806602 x
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ := w806602 i
    · exact (submatrix_one _ w522753).symm.subst (motive := w217070 N _) h1 i x
    · have a : J (Fin (g + r)) ℤ (.inr (Fin.natAdd g i)) = Pi.single (.inl (Fin.natAdd g i)) 1 := by
        ext (j | j) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
      have := h4 (.inr (Fin.natAdd g i)) (w530770 g r x)
      rw [Matrix.sub_apply, mul_apply_eq_vecMul, mul_apply_eq_vecMul, show Aᵀ _ = _ from h3 i, single_one_vecMul, row, a,
        single_one_vecMul, Matrix.smul_apply, a, Pi.single_eq_of_ne (hx i), smul_zero] at this
      rwa [Matrix.sub_apply, one_apply_ne (hx i).symm]
    · rw [Matrix.sub_apply, h2, Pi.single_eq_of_ne (w991100 x i).2, one_apply_ne (w991100 x i).2.symm]
      exact dvd_zero _
  · exact (hx x rfl).elim
  · exact ⟨0, (sub_eq_zero.2 ((congrFun (h3 x) i).trans (Pi.single_apply _ _ _))).trans (mul_zero _).symm⟩
theorem w408743.v821038 (h : w408743 N A) {y : v574918 (g + r)} (e : v641011 y = 0) (i : w613553 (g + r)) : (N : ℤ) ∣ (A *ᵥ y) i - y i := by
  rw [← sub_add_cancel A 1, add_mulVec, one_mulVec, Pi.add_apply, add_sub_cancel_right, mulVec, dotProduct]
  refine Finset.dvd_sum fun x _ => ?_
  by_cases! c : ∀ j, x ≠ .inl (Fin.natAdd g j)
  · exact (h i x c).mul_right _
  · obtain ⟨j, rfl⟩ := c
    exact Dvd.dvd.mul_left ⟨0, (congrFun e j).trans (mul_zero _).symm⟩ _
theorem w408743.mul (h : w408743 N A) (B : v460876 (g + r) ℤ) (i : w613553 (g + r)) {x : w613553 (g + r)} (hx : ∀ j, x ≠ .inl (Fin.natAdd g j)) :
    (N : ℤ) ∣ (B * A) i x - B i x := by
  rw [← Matrix.sub_apply, ← mul_sub_one]
  exact Finset.dvd_sum (s := Finset.univ) fun y _ => (h y x hx).mul_left _
end
theorem w680580 (A : v460876 g ℤ) (T : w300491 g) : v089970 (-A) T = v089970 A T := by
  have e : ∀ f : Fin g → w613553 g, (w871141 (-A)).submatrix f .inl * T + (w871141 (-A)).submatrix f .inr =
      ((w871141 A).submatrix f .inl * T + (w871141 A).submatrix f .inr) * -1 := fun f => by
    rw [mul_neg_one, map_neg, neg_add, ← Matrix.neg_mul]; rfl
  refine (congrArg₂ (fun a b : w300491 g => a * b⁻¹) (e .inl) (e .inr)).trans ?_
  beta_reduce
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (A := -1) (B := -1) (by simp), mul_neg_one, neg_one_mul, neg_mul_neg]; rfl
theorem w228789 {A : v460876 g ℤ} (h : w217070 N A (-1)) : w217070 N (-A) 1 := fun i j =>
  (dvd_neg.2 (h i j)).trans (Eq.dvd (by simp only [Matrix.sub_apply, Matrix.neg_apply]; ring))
theorem w544862 (h : 0 < N) {k : ℤ} (e : ex (k / N) = ex (1 / N)) : (N : ℤ) ∣ k - 1 := by
  obtain ⟨s, hs⟩ := w623490 e
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  exact ⟨s, Int.cast_injective (α := ℂ) (by push_cast; field_simp at hs; linear_combination hs)⟩
theorem w583121 {k : ℤ} (h : (N : ℤ) ∣ k - 1) (A : v460876 g ℤ) : w217070 N (k • A) A := fun i j =>
  (h.mul_right (A i j)).trans (sub_one_mul k (A i j)).dvd
theorem v589684 {k : ℤ} (h : (N : ℤ) ∣ k - 1) : w217070 N (fromBlocks (k • 1) 0 0 1 : v460876 g ℤ) 1 := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  exacts [(h.mul_right _).trans (sub_one_mul k ((1 : Matrix _ _ ℤ) i j)).dvd, dvd_zero _, dvd_zero _, by simp [Matrix.one_apply]]

end w228282.w954241
