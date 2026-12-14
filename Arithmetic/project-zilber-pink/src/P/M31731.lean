import Mathlib
import P.M24072

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

variable {g : ℕ}

private lemma w005211 (X Y W : Matrix (Fin g) (Fin g) ℝ) (hYW : Y * W = 1)
    (hWY : W * Y = 1) :
    fromBlocks (X * W) (-(Y + X * W * X)) W (-(W * X)) *
      fromBlocks (X * W) (-(Y + X * W * X)) W (-(W * X)) = -1 := by
  have w299453 : ∀ M : Matrix (Fin g) (Fin g) ℝ, Y * (W * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hYW, Matrix.one_mul]
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    hYW, hWY, w299453, Matrix.mul_one, neg_neg, neg_zero]
  congr 1 <;> abel

private lemma w404219 (X Y W : Matrix (Fin g) (Fin g) ℝ) (hX : Xᵀ = X) (hY : Yᵀ = Y)
    (hW : Wᵀ = W) : w522554 (fromBlocks (X * W) (-(Y + X * W * X)) W (-(W * X))) := by
  unfold w522554 Matrix.J
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add,
    ← fromBlocks_zero]
  simp only [transpose_mul, transpose_neg, transpose_add, hX, hY, hW, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero,
    zero_add, neg_neg, Matrix.mul_assoc]
  congr 1 <;> abel

private lemma w622020 {n : Type} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold IsHermitian
    rw [fromBlocks_conjTranspose, hA.1.eq, hB.1.eq, conjTranspose_zero]
  have key : star x ⬝ᵥ (fromBlocks A 0 0 B *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + star (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
    simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  rw [key]
  have w671926 := (posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 (x ∘ Sum.inl)
  have hB0 := (posSemidef_iff_dotProduct_mulVec.mp hB.posSemidef).2 (x ∘ Sum.inr)
  by_cases h : x ∘ Sum.inl = 0
  · have h' : x ∘ Sum.inr ≠ 0 := fun h' => hx <| by
      ext (i | i)
      · exact congrFun h i
      · exact congrFun h' i
    exact lt_add_of_le_of_pos w671926 (hB.dotProduct_mulVec_pos h')
  · exact lt_add_of_pos_of_le (hA.dotProduct_mulVec_pos h) hB0

private lemma w683534 (X Y W : Matrix (Fin g) (Fin g) ℝ) (hX : Xᵀ = X)
    (hY : Y.PosDef) (hW : W.PosDef) :
    (-(Matrix.J (Fin g) ℝ * fromBlocks (X * W) (-(Y + X * W * X)) W (-(W * X)))).PosDef := by
  have hP : (fromBlocks 1 X 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) *
      (fromBlocks 1 (-X) 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) = 1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp
  have hinj : Function.Injective
      (fromBlocks 1 (-X) 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).mulVec := by
    intro u v huv
    have := congrArg
      ((fromBlocks 1 X 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) *ᵥ ·) huv
    simpa [mulVec_mulVec, hP] using this
  have hD := (w622020 hW hY).conjTranspose_mul_mul_same hinj
  convert hD using 1
  rw [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  unfold Matrix.J
  rw [fromBlocks_multiply, fromBlocks_neg]
  simp only [transpose_neg, transpose_one, transpose_zero, hX, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_neg,
    neg_zero, Matrix.mul_add, Matrix.mul_assoc]
  congr 1
  abel

private lemma w428214 {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    (τ.map re)ᵀ = τ.map re ∧ (τ.map im)ᵀ = τ.map im ∧ ((τ.map im)⁻¹)ᵀ = (τ.map im)⁻¹ ∧
      τ.map im * (τ.map im)⁻¹ = 1 ∧ (τ.map im)⁻¹ * τ.map im = 1 := by
  obtain ⟨hs, hp⟩ := hτ
  have hu : IsUnit (τ.map im).det := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have hY : (τ.map im)ᵀ = τ.map im := by
    ext i j
    simp [hs.apply]
  refine ⟨?_, hY, by rw [transpose_nonsing_inv, hY], mul_nonsing_inv _ hu, nonsing_inv_mul _ hu⟩
  ext i j
  simp [hs.apply]

private lemma w132942 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal :=
  Matrix.map_mul (f := ofRealHom)

private lemma w169897 {m n : Type} (A B : Matrix m n ℝ) :
    (A + B).map ofReal = A.map ofReal + B.map ofReal := by
  ext i j
  simp

private lemma w400851 {m n : Type} (A : Matrix m n ℝ) : (-A).map ofReal = -A.map ofReal := by
  ext i j
  simp

private lemma w564358 {m₁ m₂ n : Type} (c : ℂ) (A : Matrix m₁ n ℂ) (B : Matrix m₂ n ℂ) :
    c • fromRows A B = fromRows (c • A) (c • B) := by
  ext (i | i) j <;> simp

private lemma w714631 {m n : Type} (τ : Matrix m n ℂ) :
    τ = (τ.map re).map ofReal + I • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp

private lemma w268434 {m n : Type} {A B : Matrix m n ℝ}
    (h : A.map ofReal + I • B.map ofReal = 0) : A = 0 ∧ B = 0 := by
  constructor <;> ext i j
  · simpa using congrArg (fun M : Matrix m n ℂ => (M i j).re) h
  · simpa using congrArg (fun M : Matrix m n ℂ => (M i j).im) h

theorem w191729 : w585370 := by
  intro g τ hτ
  obtain ⟨hX, hY, hW, hYW, hWY⟩ := w428214 hτ
  set X := τ.map re
  set Y := τ.map im
  set W := Y⁻¹
  have hτ' : τ = X.map ofReal + I • Y.map ofReal := w714631 τ
  have w631189 : W.map ofReal * Y.map ofReal = 1 := by
    rw [← w132942, hWY, Matrix.map_one _ ofReal_zero ofReal_one]
  refine ⟨?_, ⟨w005211 X Y W hYW hWY, w404219 X Y W hX hY hW,
    w683534 X Y W hX hτ.2 hτ.2.inv⟩, ?_⟩
  · show (fromBlocks (X * W) (-(Y + X * W * X)) W (-(W * X))).map ofReal * fromRows τ 1 =
      I • fromRows τ 1
    rw [fromBlocks_map, fromBlocks_mul_fromRows, w564358]
    congr 1
    · rw [hτ']
      simp only [w400851, w169897, w132942, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_assoc, w631189, Matrix.mul_one, smul_add, smul_smul, I_mul_I, neg_one_smul]
      abel
    · rw [hτ']
      simp only [w400851, w132942, Matrix.mul_add, Matrix.mul_smul, w631189,
        Matrix.mul_one]
      abel
  · intro a ha
    rw [← fromCols_toCols a, fromCols_map, fromCols_mul_fromRows, hτ'] at ha
    have h2 : (a.toCols₁ * X + a.toCols₂).map ofReal + I • (a.toCols₁ * Y).map ofReal = 0 := by
      rw [← ha]
      simp only [w169897, w132942, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      abel
    obtain ⟨h3, h4⟩ := w268434 h2
    have h5 : a.toCols₁ = 0 := by
      rw [← Matrix.mul_one a.toCols₁, ← hYW, ← Matrix.mul_assoc, h4, Matrix.zero_mul]
    rw [h5, Matrix.zero_mul, zero_add] at h3
    rw [← fromCols_toCols a, h5, h3, fromCols_zero]

end w810138.w468798
