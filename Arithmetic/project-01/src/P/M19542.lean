import Mathlib
import P.M52385
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex

variable {g : ℕ}

private abbrev v310132 (τ : w300491 g) : Matrix (Fin g) (Fin g) ℝ := τ.map re
private abbrev w235905 (τ : w300491 g) : Matrix (Fin g) (Fin g) ℝ := τ.map im

private lemma w545803 (τ : w300491 g) : w040329 τ = fromBlocks (v310132 τ * (w235905 τ)⁻¹)
    (-(w235905 τ + v310132 τ * (w235905 τ)⁻¹ * v310132 τ)) (w235905 τ)⁻¹
    (-((w235905 τ)⁻¹ * v310132 τ)) := rfl

private lemma w479839 {τ : w300491 g} (h : τ ∈ w499241 g) : IsUnit (w235905 τ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit

private lemma w264777 {τ : w300491 g} (h : τ.IsSymm) : (v310132 τ).IsSymm ∧ (w235905 τ).IsSymm :=
  ⟨h.map _, h.map _⟩

private lemma w857175 {τ : w300491 g} (h : τ ∈ w499241 g) : w040329 τ * w040329 τ = -1 := by
  have hu := w479839 h
  have h1 : w235905 τ * (w235905 τ)⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : (w235905 τ)⁻¹ * w235905 τ = 1 := nonsing_inv_mul _ hu
  have w860464 (M : Matrix (Fin g) (Fin g) ℝ) : w235905 τ * ((w235905 τ)⁻¹ * M) = M := by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2' (M : Matrix (Fin g) (Fin g) ℝ) : (w235905 τ)⁻¹ * (w235905 τ * M) = M := by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [w545803, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, neg_zero]
  congr 1
  · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, h1]
    abel
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      w860464, h2, Matrix.mul_one, neg_neg]
    abel
  · simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h2, neg_neg]
    abel

private lemma w116863 {τ : w300491 g} (h : τ ∈ w499241 g) : w238469 (w040329 τ) := by
  obtain ⟨hx, hy⟩ := w264777 h.1
  have hw : ((w235905 τ)⁻¹)ᵀ = (w235905 τ)⁻¹ := by rw [transpose_nonsing_inv, hy.eq]
  rw [w238469, w545803, fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add, ← fromBlocks_zero]
  simp only [transpose_mul, transpose_add, transpose_neg, hw, hx.eq, hy.eq, Matrix.mul_assoc,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul]
  congr 1 <;> abel

private lemma w267228 {τ : w300491 g} (h : τ ∈ w499241 g) : w814766 τ =
    (fromBlocks 1 (-v310132 τ) 0 1)ᵀ * fromBlocks (w235905 τ)⁻¹ 0 0 (w235905 τ) *
      fromBlocks 1 (-v310132 τ) 0 1 := by
  obtain ⟨hx, -⟩ := w264777 h.1
  rw [w814766, w545803, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_neg]
  simp only [transpose_one, transpose_zero, transpose_neg, hx.eq, Matrix.mul_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, neg_neg, neg_zero]
  congr 1
  abel

private lemma w219453 {m n : Type} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.fromBlocks (by simp) hD.1, fun v w573381 => ?_⟩
  have hv' : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra! hc
    exact w573381 (funext fun i => by
      cases i with
      | inl i => exact congrFun hc.1 i
      | inr i => exact congrFun hc.2 i)
  have key : star v ⬝ᵥ (fromBlocks A 0 0 D) *ᵥ v =
      star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) + star (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
    rw [fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [key]
  rcases hv' with hv' | hv'
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hv')
      (hD.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hD.dotProduct_mulVec_pos hv')

private lemma w526643 {τ : w300491 g} (h : τ ∈ w499241 g) : (w814766 τ).PosDef := by
  have hP : IsUnit (fromBlocks (1 : Matrix (Fin g) (Fin g) ℝ) (-v310132 τ) 0
      (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact isUnit_one
  rw [w267228 h, ← conjTranspose_eq_transpose_of_trivial]
  exact (w219453 h.2.inv h.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hP)

private lemma w388738 {τ : w300491 g} (h : τ ∈ w499241 g) : (w814766 τ).det = 1 := by
  rw [w267228 h, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_one, det_nonsing_inv_mul_det _ (w479839 h), mul_one, one_mul, mul_one]

private lemma w551220 (τ : w300491 g) (A : v460876 g ℝ) :
    w408147 τ A ↔
      A * fromBlocks (w235905 τ) (v310132 τ) 0 1 = fromBlocks (v310132 τ) (-w235905 τ) 1 0 := by
  have w795422 : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map re = A * M.map re :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.re_sum]
  have w588651 : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map im = A * M.map im :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.im_sum]
  have w855606 : ∀ {k : Type} (M N : Matrix (Fin g ⊕ Fin g) k ℂ),
      M = N ↔ M.map re = N.map re ∧ M.map im = N.map im := fun M N => by
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
    ext i j
    exact Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  have w074376 : (fromRows τ (1 : w300491 g)).map re = fromRows (v310132 τ) 1 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have w825210 : (fromRows τ (1 : w300491 g)).map im = fromRows (w235905 τ) 0 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have hK : fromBlocks (w235905 τ) (v310132 τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (w235905 τ) 0) (fromRows (v310132 τ) 1) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have hR : fromBlocks (v310132 τ) (-w235905 τ) 1 (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (v310132 τ) 1) (-fromRows (w235905 τ) 0) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  have w684552 : (I • fromRows τ (1 : w300491 g)).map re = -(fromRows τ (1 : w300491 g)).map im := by
    ext i j; simp
  have w399299 : (I • fromRows τ (1 : w300491 g)).map im = (fromRows τ (1 : w300491 g)).map re := by
    ext i j; simp
  rw [w408147, w855606, w795422, w588651, w684552, w399299, w074376, w825210, hK, hR, mul_fromCols, fromCols_inj.eq_iff]
  exact and_comm

private lemma w430460 {τ : w300491 g} (h : τ ∈ w499241 g) :
    w040329 τ * fromBlocks (w235905 τ) (v310132 τ) 0 1 =
      fromBlocks (v310132 τ) (-w235905 τ) 1 0 := by
  have h2 : (w235905 τ)⁻¹ * w235905 τ = 1 := nonsing_inv_mul _ (w479839 h)
  rw [w545803, fromBlocks_multiply]
  simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.mul_zero, add_zero, h2]
  congr 1 <;> abel

private lemma w572126 {τ : w300491 g} (h : τ ∈ w499241 g) (A : v460876 g ℝ) : w408147 τ A ↔ A = w040329 τ := by
  have hK : IsUnit (fromBlocks (w235905 τ) (v310132 τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact w479839 h
  rw [w551220, ← w430460 h]
  exact ⟨fun hA => hK.mul_left_injective hA, fun hA => hA ▸ rfl⟩

private lemma w539599 : Set.InjOn w040329 (w499241 g) := by
  intro τ₁ h₁ τ₂ h₂ he
  rw [w545803, w545803, fromBlocks_inj] at he
  obtain ⟨hA, -, hC, -⟩ := he
  have w588651 : w235905 τ₁ = w235905 τ₂ := by
    rw [← nonsing_inv_nonsing_inv _ (w479839 h₁), hC,
      nonsing_inv_nonsing_inv _ (w479839 h₂)]
  have w795422 : v310132 τ₁ = v310132 τ₂ := by
    have e1 : v310132 τ₁ = v310132 τ₁ * (w235905 τ₁)⁻¹ * w235905 τ₁ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (w479839 h₁), Matrix.mul_one]
    have e2 : v310132 τ₂ = v310132 τ₂ * (w235905 τ₂)⁻¹ * w235905 τ₂ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (w479839 h₂), Matrix.mul_one]
    rw [e1, e2, hA, w588651]
  ext i j
  exact Complex.ext (congrFun (congrFun w795422 i) j) (congrFun (congrFun w588651 i) j)

private lemma w395511 : ContinuousOn w040329 (w499241 g) := by
  have w795422 : Continuous (v310132 : w300491 g → _) := continuous_id.matrix_map continuous_re
  have w588651 : Continuous (w235905 : w300491 g → _) := continuous_id.matrix_map continuous_im
  have hinv : ContinuousOn (fun τ : w300491 g => (w235905 τ)⁻¹) (w499241 g) := by
    have w557112 : ContinuousOn (fun τ : w300491 g => ((w235905 τ).det)⁻¹) (w499241 g) :=
      (w588651.matrix_det.continuousOn).inv₀ fun τ h => (w479839 h).ne_zero
    have := w557112.smul (w588651.matrix_adjugate.continuousOn)
    refine this.congr fun τ _ => ?_
    show (τ.map im)⁻¹ = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [continuousOn_iff_continuous_domRestrict] at hinv ⊢
  have w048289 : Continuous ((w499241 g).domRestrict (v310132 : w300491 g → _)) :=
    w795422.comp continuous_subtype_val
  have w863614 : Continuous ((w499241 g).domRestrict (w235905 : w300491 g → _)) :=
    w588651.comp continuous_subtype_val
  show Continuous fun τ : w499241 g => fromBlocks (v310132 τ.1 * (w235905 τ.1)⁻¹)
    (-(w235905 τ.1 + v310132 τ.1 * (w235905 τ.1)⁻¹ * v310132 τ.1)) (w235905 τ.1)⁻¹
    (-((w235905 τ.1)⁻¹ * v310132 τ.1))
  exact Continuous.matrix_fromBlocks (w048289.matrix_mul hinv)
    ((w863614.add ((w048289.matrix_mul hinv).matrix_mul w048289)).neg) hinv (hinv.matrix_mul w048289).neg

private lemma w447337 : (w499241 g).Nonempty := by
  refine ⟨I • (1 : w300491 g), (isSymm_one (α := ℂ)).smul I, ?_⟩
  have : (I • (1 : w300491 g)).map im = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [this]
  exact PosDef.one

theorem w550940 : v804937 := fun _ =>
  ⟨fun _ h => ⟨w857175 h, w116863 h, w526643 h, w388738 h, w572126 h⟩,
    w539599, w395511, w447337⟩

end w810138
