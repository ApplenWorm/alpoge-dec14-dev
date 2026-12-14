import Mathlib
import P.M83749
import P.M76433
import P.M23513
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798.w271790
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
variable {G g r : ℕ}

theorem w760687 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {c t : ℝ} (h : ∀ i j, |Y⁻¹ i j| ≤ c) (ht : g * c < t)
    (h0 : 0 < t) (m : Fin g → ℝ) : m ⬝ᵥ m ≤ t * (m ⬝ᵥ Y *ᵥ m) := by
  have hs : Yᵀ = Y := hY.1
  have a1 := v202846 (S := -Y⁻¹) (IsSymm.neg hY.inv.1) (fun i j => by rw [Matrix.neg_apply, abs_neg]; exact h i j) ht
  have a2 := ((hY.inv.posSemidef.conjTranspose_mul_mul_same (t • Y - 1)).add a1.posSemidef).dotProduct_mulVec_nonneg m
  rw [conjTranspose_eq_transpose_of_trivial, show (t • Y - 1)ᵀ * Y⁻¹ * (t • Y - 1) + (-Y⁻¹ + t • 1) = t • (t • Y - 1) by
    simp only [transpose_sub, transpose_smul, transpose_one, hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, mul_nonsing_inv _ hY.det_pos.ne'.isUnit,
      nonsing_inv_mul _ hY.det_pos.ne'.isUnit]
    module, star_trivial, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    one_mulVec] at a2
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right a2 h0 |> fun h => h)

theorem w747690 : w108531 := by
  rintro w894543 w303567 g r m _ U H β ⟨hβ, w976298, C₂, h2⟩
  obtain ⟨C₁, h1⟩ := H.w609506
  have hm := fun u hu => H.mem _ (w976298 (x := u) hu)
  obtain ⟨C, w819175, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ v017302, ∀ i j, |(w833695 (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
    have w702372 : 0 ≤ Real.log (2 + |C₂|) := Real.log_nonneg (by linarith [abs_nonneg C₂])
    refine ⟨|C₁| * (Real.log (2 + |C₂|) + |C₂|), by positivity, fun u hu i j => (h1 _ (w976298 hu) i j).trans ?_⟩
    have h0 : 0 < u.im := hu
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ?_ (Real.log_nonneg (by linarith [norm_nonneg (U.x (β u))])) (abs_nonneg _)
    have a1 : 1 ≤ Real.exp (|C₂| * u.im) := Real.one_le_exp (by positivity)
    have a2 := (h2 u hu).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) h0.le)) (Real.exp_pos _).le (abs_nonneg _))
    have a3 := Real.log_le_log (x := 2 + ‖U.x (β u)‖) (y := (2 + |C₂|) * Real.exp (|C₂| * u.im)) (by positivity) (by linarith)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at a3
    nlinarith [mul_nonneg w702372 h0.le, abs_nonneg C₂]
  obtain ⟨N, w, a1, a2⟩ := shift w894543 hβ hm hC
  obtain ⟨C', hC'⟩ := w303567 _ _ a1 fun u hu => (a2 u hu).1
  have hs : ∀ u ∈ v017302, w074208 (v918804 (sym (β u))) ∈ w624951 g := fun u hu =>
    show sym _ ∈ w499241 g from (w809892 (w079800 _)).symm ▸ (hm u hu).2
  obtain ⟨C'', hC''⟩ := w303567 g (fun u => w074208 (v918804 (sym (β u)))) (fun u hu => (w083829 _).comp (hβ u hu)) hs
  obtain ⟨K, w456038, w475049, w824431, w353047, w629055⟩ : ∃ K : ℝ, 1 ≤ K ∧ 2 * C ≤ K ∧ |C'| * 5 + |N| * 3 * ‖w‖ ≤ K ∧ |C''| * 5 ≤ K ∧
      g * (|C''| * 5) < K := by
    have w747348 : 0 ≤ |C'| * 5 + |N| * 3 * ‖w‖ := by positivity
    have w583709 : 0 ≤ |C''| * 5 := by positivity
    have w462446 : 0 ≤ g * (|C''| * 5) := by positivity
    refine ⟨1 + 2 * C + (|C'| * 5 + |N| * 3 * ‖w‖) + |C''| * 5 + g * (|C''| * 5), ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨K, w456038, fun u hx hy => ?_⟩
  have h0 : 0 < u.im := by linarith
  have hu : u ∈ v017302 := h0
  have w747348 : u.im ≤ Real.exp (K * u.im) := by nlinarith [Real.add_one_le_exp (K * u.im)]
  have w277002 := Real.exp_pos (K * u.im)
  have w583709 : w927159 u ≤ 5 * Real.exp (K * u.im) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w747348 (by norm_num))
    rw [w927159, div_le_iff₀ h0, Complex.sq_norm, normSq_apply]
    simp only [add_re, I_re, add_zero, add_im, I_im]
    nlinarith [abs_le.1 hx]
  have w462446 : ‖u + I‖ ≤ 3 * Real.exp (K * u.im) := by
    have := norm_add_le u I
    have := norm_le_abs_re_add_abs_im u
    rw [norm_I, abs_of_pos h0] at *
    linarith
  have w810668 : ∀ c : ℝ, c * w927159 u ≤ |c| * 5 * Real.exp (K * u.im) := fun c => by
    rw [mul_assoc]; exact mul_le_mul (le_abs_self c) w583709 (w263417 hu) (abs_nonneg c)
  refine ⟨⟨fun p => ((hC'' u hu).1 p).trans ((w810668 _).trans (mul_le_mul_of_nonneg_right w353047 w277002.le)),
    w760687 (hs u hu).2 (fun i j => ((hC'' u hu).2 (.inr i) (.inl j)).trans (w810668 _)) ?_ (by positivity)⟩,
    fun p => le_trans ?_ (mul_le_mul_of_nonneg_right w824431 w277002.le), fun i j => ?_⟩
  · rw [← mul_assoc]; exact mul_lt_mul_of_pos_right w629055 w277002
  · have c1 := ((hC' u hu).1 p).trans (w810668 _)
    have c2 := norm_sub_le ((β u + (N * (u + I)) • w) p) (N * (u + I) * w p)
    have w915672 := mul_le_mul (mul_le_mul_of_nonneg_left w462446 (abs_nonneg N)) (norm_le_pi_norm w p) (norm_nonneg _) (by positivity)
    rw [show (β u + (N * (u + I)) • w) p - N * (u + I) * w p = β u p from add_sub_cancel_right _ _, norm_mul, norm_mul,
      norm_real, Real.norm_eq_abs] at c2
    linarith
  · refine (Real.exp_le_exp.2 ((hC u hu i j).trans (?_ : _ ≤ K * u.im))).trans (le_mul_of_one_le_left w277002.le w456038)
    nlinarith [mul_nonneg w819175 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 w475049) h0.le]

theorem v489398 (τ : w300491 g) : (fromRows τ (1 : w300491 g))ᴴ * (Matrix.J (Fin g) ℂ * fromRows τ (1 : w300491 g)) = τ - τᴴ := by
  rw [Matrix.J, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]
theorem w490438 (γ : w467740 g) {τ τ' D : w300491 g} (hτ' : τ'.IsSymm)
    (h : w154094 ℂ γ * fromRows τ (1 : w300491 g) = fromRows τ' (1 : w300491 g) * D) (j : Fin g) : (τ j j).im =
      (fun i => (D i j).re) ⬝ᵥ τ'.map im *ᵥ (fun i => (D i j).re) + (fun i => (D i j).im) ⬝ᵥ τ'.map im *ᵥ fun i => (D i j).im := by
  have e1 : (w154094 ℂ γ)ᴴ * Matrix.J (Fin g) ℂ * w154094 ℂ γ = Matrix.J (Fin g) ℂ := by
    have w513829 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
      ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
    have := congrArg (·.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 γ.2)
    simp only [Matrix.map_mul, w513829] at this
    rw [show (w154094 ℂ γ)ᴴ = γ.1ᵀ.map (Int.castRingHom ℂ) by ext i j; simp [w154094]]
    exact this
  have e2 : τ - τᴴ = Dᴴ * ((τ' - τ'ᴴ) * D) := by
    rw [← v489398, ← v489398, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (w154094 ℂ γ)ᴴ, ← conjTranspose_mul, h, e1,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have w694113 := congrArg (fun A : w300491 g => (A j j).im) e2
  simp only [Matrix.mul_apply, Finset.mul_sum, im_sum, Matrix.sub_apply, conjTranspose_apply, sub_im, star_def, conj_im,
    sub_neg_eq_add] at w694113
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [two_mul (τ j j).im, w694113]
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hτ'.apply i k]
  simp only [mul_im, mul_re, sub_re, sub_im, conj_re, conj_im]
  ring

theorem w653036 : w941644 := by
  intro a2 w367541 w345179 g M 𝒯 hL
  obtain ⟨-, -, -, w713276, -, -, w451795, -⟩ := a2 g M 𝒯 hL
  obtain ⟨-, -, c', c, η, hc, hcc, -, w418967, -, hB⟩ := hL
  obtain ⟨C, δ, hδ, w554030⟩ := hB.decay
  refine ⟨1 + g.factorial * c⁻¹ ^ g / δ ^ 2, g, fun v w573381 X hX hs => ?_⟩
  obtain ⟨γ, hγ⟩ := w418967 _ w573381
  replace hγ := w222390 hc hcc hγ
  obtain ⟨-, e1, e2, -⟩ := (w345179 g v).2 γ ((w367541 g).2.2.2 γ v w573381).1
  rw [e1] at e2
  have w747348 : ∀ (m : Fin g → ℝ) (i), c ^ 2 * m i ^ 2 ≤ m ⬝ᵥ (v089970 γ.1 (sym v)).map im *ᵥ m := fun m i => by
    refine le_trans ?_ (hγ.2.2.2.1 m)
    rw [sq c, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hγ.2.1 i) (sq_nonneg _)).trans (Finset.single_le_sum
      (f := fun i => (v089970 γ.1 (sym v) i i).im * m i ^ 2) (fun k _ => mul_nonneg (hc.le.trans (hγ.2.1 k)) (sq_nonneg _))
      (Finset.mem_univ i))) hc.le
  have w583709 : ∀ i j, ‖den γ.1 (sym v) i j‖ ≤ c⁻¹ * X := fun i j => by
    have a1 := (add_le_add (w747348 _ i) (w747348 _ i)).trans_eq (w490438 γ hγ.1.1 e2 j).symm
    have a2 := (im_le_norm _).trans (hs.1 (w899098 j j))
    rw [← w456295 v j j] at a2
    rw [le_inv_mul_iff₀ hc]
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [mul_pow, Complex.sq_norm, normSq_apply]
    nlinarith
  have w462446 : ‖(den γ.1 (sym v)).det‖ ≤ g.factorial * (c⁻¹ * X) ^ g := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) w583709
    rwa [Fintype.card_fin, nsmul_eq_mul] at this
  obtain ⟨⟨i, hi⟩, -⟩ := w554030 _ hγ
  have w810668 := pow_le_pow_left₀ hδ.le (hi.trans (norm_le_pi_norm _ i)) 2
  rw [w451795 γ _ w573381] at w810668
  have w623347 := norm_pos_iff.2 (w713276 _ w573381)
  have w355749 : ‖w814753 M (sym v)‖⁻¹ ^ 2 ≤ g.factorial * c⁻¹ ^ g / δ ^ 2 * X ^ g := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), inv_pow, inv_mul_le_iff₀' (by positivity), mul_assoc _ _ (X ^ g),
      ← mul_pow]
    exact w810668.trans (mul_le_mul_of_nonneg_right w462446 (by positivity))
  have w331617 := one_le_pow₀ hX (n := g)
  nlinarith [sq_nonneg (‖w814753 M (sym v)‖⁻¹ - 1), inv_pos.2 w623347]

end w228282.w468798.w271790
