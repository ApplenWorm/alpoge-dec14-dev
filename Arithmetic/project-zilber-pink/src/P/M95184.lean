import P.M64158

set_option autoImplicit false
noncomputable section
namespace v805736.w696799
open Matrix Complex
open w810138 (w300491 v460876 w467740 v089970 den w408147 w499241 w040329)
variable {g : ℕ}

theorem v817012 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem v881710 {n : Type} [DecidableEq n] : (1 : Matrix n n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
def v952775 (u : v460876 g ℝ) (τ : w300491 g) : w300491 g := (u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂
theorem w581994 (u : v460876 g ℝ) (τ : w300491 g) : u.map ofReal * fromRows τ (1 : w300491 g) = fromRows (v952775 u τ) (w955545 u τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (u.map ofReal)]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one]; rfl
theorem v489398 (A B : w300491 g) : fromCols A (1 : w300491 g) * J (Fin g) ℂ * fromRows B (1 : w300491 g) = B - A := by
  rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp [neg_add_eq_sub]
theorem w313531 {τ : w300491 g} (h : τ.IsSymm) : τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, h.apply i j, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact (sub_conj _).trans (by push_cast; ring)
theorem w886874 {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {A : E → Matrix n n ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  exact Differentiable.fun_sum fun σ _ x =>
    ((HasFDerivAt.finsetProd fun i _ => (h _ _ x).hasFDerivAt).differentiableAt).const_mul _

theorem v537254 (l1 : w810138.v804937) {u : v460876 g ℝ} (hu : u ∈ symplecticGroup (Fin g) ℝ) {τ : w300491 g} (h : τ ∈ w499241 g) :
    IsUnit (w955545 u τ).det ∧ w399316 u τ ∈ w499241 g ∧ w040329 (w399316 u τ) = u * w040329 τ * u⁻¹ ∧
      ‖(w955545 u τ).det‖ ^ 2 * ((w399316 u τ).map im).det = (τ.map im).det := by
  obtain ⟨-, -, p, -, c⟩ := (l1 g).1 τ h
  have d := SymplecticGroup.symplectic_det hu
  have s := SymplecticGroup.mem_iff'.1 hu
  have w136914 : u⁻¹.map ofReal * (u.map ofReal * fromRows τ (1 : w300491 g)) = fromRows τ (1 : w300491 g) := by
    rw [← Matrix.mul_assoc, ← v817012, nonsing_inv_mul _ d, v881710, Matrix.one_mul]
  have e : (u * w040329 τ * u⁻¹).map ofReal * fromRows (v952775 u τ) (w955545 u τ) = I • fromRows (v952775 u τ) (w955545 u τ) := by
    rw [← w581994, v817012, v817012, Matrix.mul_assoc, w136914, Matrix.mul_assoc, (c _).2 rfl, Matrix.mul_smul]
  have p' : (-(J (Fin g) ℝ * (u * w040329 τ * u⁻¹))).PosDef := by
    convert p.conjTranspose_mul_mul_same (B := u⁻¹)
      (mulVec_injective_iff_isUnit.2 (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 d))) using 1
    have : u⁻¹ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * u := by
      nth_rewrite 1 [← s]
      rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ d, transpose_one, one_mul]
    rw [conjTranspose_eq_transpose_of_trivial, w810138.w814766, mul_neg, neg_mul, ← mul_assoc u⁻¹ᵀ, this]
    simp only [mul_assoc]
  generalize u * w040329 τ * u⁻¹ = Y at e p'
  have w978985 : Y.toBlocks₂₁.PosDef := by
    convert p'.submatrix Sum.inl_injective using 1
    ext i j; simp [J, mul_apply, toBlocks₂₁, one_apply]
  have e2 : Y.toBlocks₂₁.map ofReal * v952775 u τ + Y.toBlocks₂₂.map ofReal * w955545 u τ = I • w955545 u τ := by
    rw [← fromBlocks_toBlocks (Y.map ofReal), fromBlocks_mul_fromRows] at e
    exact congrArg toRows₂ e
  obtain ⟨σ, w694113, w033666⟩ : ∃ σ : w300491 g, v952775 u τ = σ * w955545 u τ ∧ σ.map im = Y.toBlocks₂₁⁻¹ :=
    ⟨I • Y.toBlocks₂₁⁻¹.map ofReal - (Y.toBlocks₂₁⁻¹ * Y.toBlocks₂₂).map ofReal, by
      rw [v817012, sub_mul, smul_mul_assoc, ← mul_smul_comm, ← e2, mul_add, mul_assoc, add_sub_cancel_right, ← mul_assoc,
        ← v817012, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 w978985.isUnit), v881710, one_mul], by ext; simp⟩
  have w574061 : u.map ofReal * fromRows τ (1 : w300491 g) = fromRows σ (1 : w300491 g) * w955545 u τ := by
    rw [w581994, fromRows_mul, one_mul, w694113]
  have q : IsUnit (w955545 u τ).det := by
    rw [w574061, ← Matrix.mul_assoc, w581994, fromRows_mul] at w136914
    exact isUnit_det_of_left_inverse (congrArg toRows₂ w136914)
  have q' := (isUnit_iff_isUnit_det _).2 q
  rw [show w399316 u τ = σ from (congrArg (· * _) w694113).trans (mul_nonsing_inv_cancel_right _ _ q)]
  have k : ∀ A B Q : w300491 g, fromCols A (1 : w300491 g) * uᵀ.map ofReal = Q * fromCols B (1 : w300491 g) →
      Q * (σ - B) * w955545 u τ = τ - A := fun A B Q a => by
    rw [← v489398, ← v489398, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc, ← w574061]
    nth_rewrite 2 [← map_J _ ofRealHom]
    rw [← s]
    erw [v817012, v817012, map_J _ ofRealHom]
    simp only [Matrix.mul_assoc]
  have w122443 := k τᵀ σᵀ (w955545 u τ)ᵀ (by
    simpa only [transpose_mul, transpose_fromRows, transpose_one, transpose_map] using congrArg transpose w574061)
  have w093005 := k τᴴ σᴴ (w955545 u τ)ᴴ (by
    have := congrArg conjTranspose w574061
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
      show (u.map ofReal)ᴴ = uᵀ.map ofReal by ext; simp] at this)
  rw [h.1.eq, sub_self, q'.mul_left_eq_zero, ((isUnit_transpose _).2 q').mul_right_eq_zero, sub_eq_zero] at w122443
  have hσ : σ ∈ w499241 g := ⟨w122443.symm, w033666 ▸ w978985.inv⟩
  refine ⟨q, hσ, ((((l1 g).1 σ hσ).2.2.2.2 _).1 ?_).symm, ?_⟩
  · rw [← w581994, w574061, ← Matrix.mul_assoc, ← Matrix.smul_mul] at e
    exact (mul_nonsing_inv_cancel_right _ _ q).symm.trans (by rw [e, mul_nonsing_inv_cancel_right _ _ q])
  · rw [w313531 h.1, w313531 hσ.1, mul_smul_comm, smul_mul_assoc] at w093005
    have := congrArg det (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) w093005)
    rw [det_mul, det_mul, det_conjTranspose, mul_right_comm, star_def, conj_mul'] at this
    erw [← ofRealHom.map_det, ← ofRealHom.map_det] at this
    exact ofReal_injective (by push_cast; exact this)

theorem w950836 (l1 : w810138.v804937) : w550012 := by
  refine fun g => ⟨fun δ τ => ?_, fun δ => ?_, fun τ => ?_, fun u hu => ?_⟩
  · have : (w041377 δ).map ofReal = δ.1.map (Int.cast : ℤ → ℂ) := by ext; simp [w041377]
    simp only [w399316, w955545, this]
    exact ⟨rfl, rfl⟩
  · have := congrArg (·.map (Int.castRingHom ℝ)) (SymplecticGroup.mem_iff'.1 δ.2)
    simp only [Matrix.map_mul, map_J] at this
    exact SymplecticGroup.mem_iff'.2 this
  · have := w581994 1 τ
    rw [v881710, Matrix.one_mul, fromRows_ext_iff] at this
    change v952775 1 τ * _ = _
    rw [← this.1, ← this.2, inv_one, mul_one]
  have a : ∀ A B : w300491 g, ∀ i j, Differentiable ℂ fun x : Fin g → Fin g → ℂ => (A * Matrix.of x + B) i j := fun A B i j => by
    simp only [Matrix.add_apply, mul_apply, of_apply]
    fun_prop
  have b : Differentiable ℂ fun x : Fin g → Fin g → ℂ => (w955545 u (Matrix.of x)).det := w886874 (a _ _)
  refine ⟨b.differentiableOn, fun p q => ?_, fun τ h => ?_⟩
  · simp only [w750543, w399316, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_apply (N := _ • _), Matrix.smul_apply, adjugate_apply,
      smul_eq_mul]
    refine DifferentiableOn.fun_sum fun k _ => (a _ _ _ _).differentiableOn.mul (.mul
      (b.differentiableOn.inv fun x h => (v537254 l1 hu h).1.ne_zero) (Differentiable.differentiableOn ?_))
    refine w886874 fun i j => ?_
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, a _ _ _ _]
  · obtain ⟨q, c1, c2, w915672⟩ := v537254 l1 hu h
    refine ⟨c1, c2, w915672, fun v _ => ?_⟩
    have := w581994 (v * u) τ
    rw [v817012, Matrix.mul_assoc, w581994, ← nonsing_inv_mul_cancel_right _ (v952775 u τ) q] at this
    nth_rewrite 3 [← one_mul (w955545 u τ)] at this
    rw [← fromRows_mul, ← Matrix.mul_assoc, w581994, fromRows_mul, fromRows_ext_iff] at this
    refine ⟨?_, this.2.symm⟩
    change v952775 _ _ * _ = v952775 _ _ * _
    rw [← this.1, ← this.2, Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ q]
    rfl

end v805736.w696799
