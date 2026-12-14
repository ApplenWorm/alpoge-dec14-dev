import P.M79329
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g : ℕ}

theorem w731977 (γ δ : w467740 g) : w154094 ℝ (γ * δ) = w154094 ℝ γ * w154094 ℝ δ := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem w081880 : w154094 ℝ (1 : w467740 g) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem w001106 (γ : w467740 g) : (w154094 ℝ γ)ᵀ * J (Fin g) ℝ * w154094 ℝ γ = J (Fin g) ℝ := by
  have hm : ∀ a b : v460876 g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have w513829 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  unfold w154094
  rw [← w513829, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]

theorem w353516 (w079641 : v972529) (γ : w467740 g) (τ : w300491 g) (hτ : τ ∈ w499241 g) (x : w613553 g → ℝ) :
    v156560 (v089970 γ.1 τ) (w154094 ℝ γ *ᵥ x) = v156560 τ x := by
  have e0 : toR (v886128 γ.1) = w154094 ℝ γ := by ext i j; simp [toR, v886128, w154094]
  have e1 : w154094 ℝ γ⁻¹ * w154094 ℝ γ = 1 := by rw [← w731977, inv_mul_cancel, w081880]
  have e := (((w079641 g).2.2.2 _ ((w079641 g).2.1 γ).1).2 τ hτ).2.1
  rw [← (w079641 g).1, e0, inv_eq_left_inv e1] at e
  have w694113 : (w154094 ℝ γ)ᵀ * (w814766 (v089970 γ.1 τ) * w154094 ℝ γ) = w814766 τ := by
    unfold w814766
    rw [e]
    calc _ = -((w154094 ℝ γ)ᵀ * J (Fin g) ℝ * w154094 ℝ γ * w040329 τ * (w154094 ℝ γ⁻¹ * w154094 ℝ γ)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = _ := by rw [e1, w001106, Matrix.mul_one]
  unfold v156560
  rw [← w694113, mulVec_mulVec, ← mulVec_mulVec x (w154094 ℝ γ)ᵀ, dotProduct_mulVec x, vecMul_transpose]

theorem w499907 {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) (B : ℝ)
    (h : ∀ i, Q i i ≤ B) : w488775 B Q := by
  intro i j
  have hs : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
  have h1 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, hs] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h i, h j]

theorem w490184 (B : ℝ) (A : v460876 g ℝ) (h : w488775 B A) : w488775 B (J (Fin g) ℝ * A) := by
  rintro (i | i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inr i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inl i) j

theorem w792884 (B : ℝ) (A : v460876 g ℝ) (h : w488775 B A) : w488775 B (A * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inr j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inl j)

theorem w313975 (τ : w300491 g) (i : w613553 g) : v156560 τ (Pi.single i 1) = w814766 τ i i := by simp [v156560]

theorem w080866 (τ : w300491 g) (B : ℝ) (h : w488775 B (w040329 τ)) (i : w613553 g) : v156560 τ (Pi.single i 1) ≤ B := by
  rw [w313975]
  exact (neg_le_abs _).trans (w490184 B _ h i i)

theorem w693528 (l1 : v804937) (τ : w300491 g) (hτ : τ ∈ w499241 g) (B : ℝ) (h : w488775 B (w040329 τ)) (y : w613553 g → ℝ) (i : w613553 g) :
    0 < B ∧ y i ^ 2 ≤ B * v156560 τ y := by
  obtain ⟨h1, -, hP, -⟩ := (l1 g).1 τ hτ
  have hB : 0 < B := lt_of_lt_of_le (by rw [w313975]; exact hP.diag_pos) (w080866 τ B h i)
  have e : w814766 τ * -(w040329 τ * J (Fin g) ℝ) = 1 := by
    unfold w814766
    rw [neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (w040329 τ), h1, neg_one_mul, Matrix.mul_neg, J_squared, neg_neg]
  have e0 : w814766 τ *ᵥ (-(w040329 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) = Pi.single i 1 := by rw [mulVec_mulVec, e, one_mulVec]
  have hz : (-(w040329 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) i ≤ B := by
    rw [mulVec_single_one]
    exact (neg_le_abs _).trans (w792884 B _ h i i)
  generalize -(w040329 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1 = z at e0 hz
  have hs : (w814766 τ)ᵀ = w814766 τ := by simpa using hP.isHermitian.eq
  have e2 : z ⬝ᵥ w814766 τ *ᵥ y = y i := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]; simp
  have w694113 := hP.posSemidef.dotProduct_mulVec_nonneg (B • y - y i • z)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_single, mul_one, Pi.sub_apply, Pi.smul_apply] at w694113
  refine ⟨hB, le_of_mul_le_mul_left ?_ hB⟩
  unfold v156560
  nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (y i))]

theorem w383630 (l1 : v804937) (τ τ' : w300491 g) (hτ' : τ' ∈ w499241 g) (B μ : ℝ) (A : v460876 g ℝ) (hμ : 0 ≤ μ) (h : w488775 B (w040329 τ))
    (h' : w488775 B (w040329 τ')) (hA : ∀ x, v156560 τ' (A *ᵥ x) ≤ μ ^ 2 * v156560 τ x) (C : ℝ) (hC : 1 ≤ C) : w488775 (C * B * μ) A := by
  intro i j
  obtain ⟨hB, h1⟩ := w693528 l1 τ' hτ' B h' (A *ᵥ Pi.single j 1) i
  have h2 := (hA (Pi.single j 1)).trans (mul_le_mul_of_nonneg_left (w080866 τ B h j) (sq_nonneg μ))
  have h3 : A i j ^ 2 ≤ (B * μ) ^ 2 := by
    have e : (A *ᵥ Pi.single j 1) i = A i j := by simp
    rw [e] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hB.le]
  have h4 := abs_le_of_sq_le_sq' h3 (by positivity)
  have h5 : B * μ ≤ C * B * μ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC
  rw [Real.norm_eq_abs]
  exact (abs_le.2 h4).trans h5

theorem w916522 (τ : w300491 g) (hτ : τ ∈ w499241 g) (B : ℝ) (hB : 1 ≤ B) (h : w488775 B (w040329 τ)) : w488775 ((g + 1) * B ^ 2) τ := by
  have hY : w488775 B (τ.map im) := by
    refine w499907 _ hτ.2 B fun i => le_trans ?_ (w080866 τ B h (.inr i))
    have e : (Pi.single (.inr i) 1 : w613553 g → ℝ) = Sum.elim (0 : Fin g → ℝ) (Pi.single i 1) := by
      ext (j | j) <;> simp [Pi.single_apply]
    have := hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg (0 - τ.map re *ᵥ Pi.single i 1)
    rw [star_trivial] at this
    rw [e, w056436 τ hτ.1]
    refine le_add_of_nonneg_of_le this (le_of_eq ?_)
    simp
  intro i j
  have e : τ.map re = τ.map re * (τ.map im)⁻¹ * τ.map im := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hτ.2.det_pos.ne'.isUnit, Matrix.mul_one]
  have hX : |(τ i j).re| ≤ g * B ^ 2 := by
    have e1 : (τ i j).re = ∑ k, (τ.map re * (τ.map im)⁻¹) i k * τ.map im k j := congrFun (congrFun e i) j
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ 2) fun k _ => ?_).trans (by simp))
    rw [abs_mul, sq]
    exact mul_le_mul (h (.inl i) (.inl k)) (hY k j) (abs_nonneg _) (by linarith)
  have hY' : |(τ i j).im| ≤ B := hY i j
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  nlinarith

theorem w180622 : w617879 := by
  intro l1 w079641 g
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ w499241 g, ∀ x, 0 ≤ v156560 τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : w467740 g) (x : w613553 g → ℝ), w154094 ℝ γ *ᵥ (w154094 ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← w731977, mul_inv_cancel, w081880, one_mulVec]
  have w512847 : ∀ (γ : w467740 g) (B : ℝ), w488775 B (w154094 ℝ γ) → w488775 B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, hC, fun τ hτ => ⟨fun γ x => w353516 w079641 γ τ hτ x, w916522 τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => w383630 l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' w745764 x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨w512847 _ _ ?_, w512847 _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (w745764 x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (w745764 x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change v156560 _ _ ≤ κ * v156560 _ _ ∧ v156560 _ _ ≤ κ * v156560 _ _
    rw [← hx γ x, w353516 w079641 γ τ hτ, w353516 w079641 γ τ' hτ']
    exact hE _
  · have e : w040329 τ' = J (Fin g) ℝ * w814766 τ' := by
      unfold w814766
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine w490184 _ _ (w499907 _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← w313975]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (w080866 τ B h i) (by linarith))
  · refine w383630 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : v156560 τ _ ≤ κ * v156560 τ' _ := (hE (w154094 ℝ γ *ᵥ x)).2
    rw [e, w353516 w079641 γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine w383630 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← w353516 w079641 γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))

end w810138.w527224
