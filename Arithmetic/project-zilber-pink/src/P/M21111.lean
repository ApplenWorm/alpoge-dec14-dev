import Mathlib
import P.M52385
import P.M99660

noncomputable section
namespace w810138.w123293
open Matrix Complex w810138.w881643
open scoped ComplexOrder
variable {g : ℕ}

theorem w132942 (A B : Matrix (Fin g) (Fin g) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem w503532 (A : v460876 g ℝ) : toC (-A) = -toC A := by
  ext i j
  simp [toC]

theorem w475526 (τ : w300491 g) : (w805591 (w199037 τ))ᴴ = (w805591 τ)ᵀ := by
  have h := w993256 (w199037 τ)
  rw [w534740] at h
  rw [Matrix.conjTranspose, Matrix.transpose_map, ← h]
  rfl

theorem w640132 {τ : w300491 g} (hτ : τ.IsSymm) : J (Fin g) ℂ * w073643 τ = -(w805591 τ)ᵀ := by
  simp [Matrix.J, w073643, w805591, Matrix.fromBlocks_mul_fromRows, Matrix.transpose_fromCols, hτ.eq]

theorem w352080 {τ : w300491 g} (h : τ ∈ w499241 g) {X X' : v460876 g ℂ}
    (h₁ : X * w073643 τ = X' * w073643 τ) (h₂ : X * w073643 (w199037 τ) = X' * w073643 (w199037 τ)) : X = X' := by
  have hs := split h
  have key : ∀ Z : v460876 g ℂ, (2 * I) • Z = Z * w073643 τ * ((τ.map im)⁻¹).map ofReal * w805591 (w199037 τ) -
      Z * w073643 (w199037 τ) * ((τ.map im)⁻¹).map ofReal * w805591 τ := by
    intro Z
    have := congrArg (Z * ·) hs
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc]
    exact this.symm
  have w310647 : (2 * I : ℂ) ≠ 0 := by simp
  apply smul_right_injective _ w310647
  simp only [key, h₁, h₂]


theorem w135101 {τ₀ : w300491 g} (h : τ₀ ∈ w499241 g) (s : w300491 g) :
    toC (w814766 τ₀ * (1 - w237774 τ₀ s * w237774 τ₀ s)) * w073643 τ₀ =
      (I • (w805591 τ₀)ᵀ) * (1 - s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) * s *
        ((2 * I) • (τ₀.map im).map ofReal)) := by
  have hY : toC (w237774 τ₀ s) = w073643 (w199037 τ₀) * s * w805591 (w199037 τ₀) +
      w073643 τ₀ * s.map (starRingEnd ℂ) * w805591 τ₀ := by
    rw [w482151, w037308]
    rfl
  have w751050 : toC (w237774 τ₀ s) * w073643 τ₀ =
      w073643 (w199037 τ₀) * s * ((2 * I) • (τ₀.map im).map ofReal) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (w073643 τ₀ * _), w399365, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc (w073643 (w199037 τ₀) * s), w389883]
  have w297935 : toC (w237774 τ₀ s) * w073643 (w199037 τ₀) =
      w073643 τ₀ * s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (w073643 (w199037 τ₀) * s), w399365, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc (w073643 τ₀ * _), w592998]
  have w294601 : toC (w237774 τ₀ s) * toC (w237774 τ₀ s) * w073643 τ₀ = w073643 τ₀ * (s.map (starRingEnd ℂ) *
      (-((2 * I) • (τ₀.map im).map ofReal)) * s * ((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [Matrix.mul_assoc, w751050, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w297935]
    simp only [Matrix.mul_assoc]
  have hq : toC (w814766 τ₀) = -(J (Fin g) ℂ * toC (w040329 τ₀)) := by
    rw [w814766, w503532, w128584, w162052]
  rw [w128584, w945738, w220188, w128584, hq, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, w294601,
    ← Matrix.mul_one (w073643 τ₀), Matrix.mul_assoc (w073643 τ₀) 1, Matrix.one_mul, ← Matrix.mul_sub,
    ← Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_assoc, w450311 h, Matrix.mul_smul, w640132 h.1]
  simp

theorem w226170 (τ₀ D : w300491 g) :
    ((2 : ℂ) • ((w805591 (w199037 τ₀))ᴴ * D * w805591 (w199037 τ₀) + ((w805591 (w199037 τ₀))ᴴ * D * w805591 (w199037 τ₀))ᵀ)) * w073643 τ₀ =
      (2 : ℂ) • ((w805591 τ₀)ᵀ * D * ((2 * I) • (τ₀.map im).map ofReal)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, w475526, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc _ (w805591 (w199037 τ₀)), w389883,
    Matrix.mul_assoc ((w805591 (w199037 τ₀))ᵀ), Matrix.mul_assoc Dᵀ, w399365, Matrix.mul_zero, Matrix.mul_zero,
    add_zero]

theorem w645842 (W y t s : w300491 g) (hW : W * y = 1) :
    I • (1 - t * -((2 * I) • y) * s * ((2 * I) • y)) =
      (2 : ℂ) • (((1 / 4 : ℂ) • W - t * y * s) * ((2 * I) • y)) := by
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
    smul_neg, smul_smul, Matrix.mul_assoc, hW, smul_sub, sub_neg_eq_add, smul_add]
  have e1 : I * (2 * I * (2 * I)) = -(2 * (2 * I)) := by
    ring_nf
    rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]
    ring
  have e2 : (2 : ℂ) * (2 * I * (1 / 4)) = I := by ring
  rw [e1, e2, neg_smul, ← sub_eq_add_neg]

theorem w500760 {τ₀ : w300491 g} (h : τ₀ ∈ w499241 g) {s : w300491 g} (hs : s ∈ w739387 τ₀) :
    (w814766 τ₀ * (1 - w237774 τ₀ s * w237774 τ₀ s)).PosDef := by
  obtain ⟨hsym, hD⟩ := hs
  set D : w300491 g := (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s
    with w134855
  set H : v460876 g ℂ := (w805591 (w199037 τ₀))ᴴ * D * w805591 (w199037 τ₀) with hH
  have w259825 : ((τ₀.map im)⁻¹).map ofReal * (τ₀.map im).map ofReal = 1 := by
    rw [← w132942, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit),
      Matrix.map_one _ ofReal_zero ofReal_one]
  have w944985 : sᴴ = s.map (starRingEnd ℂ) := by
    rw [Matrix.conjTranspose, hsym.eq]
    rfl
  have w307251 : toC (w814766 τ₀ * (1 - w237774 τ₀ s * w237774 τ₀ s)) * w073643 τ₀ = ((2 : ℂ) • (H + Hᵀ)) * w073643 τ₀ := by
    rw [w135101 h, hH, w226170, w134855, w944985, Matrix.smul_mul, Matrix.mul_assoc (w805591 τ₀)ᵀ,
      ← Matrix.mul_smul, ← Matrix.mul_smul, w645842 _ _ _ _ w259825]
  have w058356 : D.map (starRingEnd ℂ) = Dᵀ := by
    conv_rhs => rw [← (hD.1 : Dᴴ = D)]
    ext i j
    simp [Matrix.conjTranspose_apply]
  have w069535 : H.map (starRingEnd ℂ) = Hᵀ := by
    have hL : ((w805591 (w199037 τ₀))ᴴ).map (starRingEnd ℂ) = (w805591 (w199037 τ₀))ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    have hL' := w993256 (w199037 τ₀)
    rw [w534740] at hL'
    rw [hH, Matrix.map_mul, Matrix.map_mul, hL, w058356, hL', Matrix.transpose_mul, Matrix.transpose_mul,
      w475526, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hFc : ((2 : ℂ) • (H + Hᵀ)).map (starRingEnd ℂ) = (2 : ℂ) • (H + Hᵀ) := by
    have w853196 : Hᵀ.map (starRingEnd ℂ) = H := by
      rw [Matrix.transpose_map, w069535, Matrix.transpose_transpose]
    ext i j
    have a := congrFun (congrFun w069535 i) j
    have b := congrFun (congrFun w853196 i) j
    simp only [Matrix.map_apply] at a b
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
      map_ofNat, a, b]
    ring
  have hR : toC (w814766 τ₀ * (1 - w237774 τ₀ s * w237774 τ₀ s)) * w073643 (w199037 τ₀) =
      ((2 : ℂ) • (H + Hᵀ)) * w073643 (w199037 τ₀) := by
    have := congrArg (fun X => X.map (starRingEnd ℂ)) w307251
    simp only [Matrix.map_mul] at this
    rwa [w273380, w444519, hFc] at this
  have hE := w352080 h w307251 hR
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    apply w490281
    rw [w761170, hE, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  · intro x hx
    set w972207 : w613553 g → ℂ := fun i => (x i : ℂ) with hxc
    have w254445 : star w972207 = w972207 := by
      funext i
      simp [w972207]
    have e1 : ((star x ⬝ᵥ (w814766 τ₀ * (1 - w237774 τ₀ s * w237774 τ₀ s)) *ᵥ x : ℝ) : ℂ) =
        w972207 ⬝ᵥ (toC (w814766 τ₀ * (1 - w237774 τ₀ s * w237774 τ₀ s)) *ᵥ w972207) := by
      simp [w972207, toC, dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    have w694113 : w972207 ⬝ᵥ (H *ᵥ w972207) = star (w805591 (w199037 τ₀) *ᵥ w972207) ⬝ᵥ (D *ᵥ (w805591 (w199037 τ₀) *ᵥ w972207)) := by
      rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, w254445]
    have e2 : w972207 ⬝ᵥ (((2 : ℂ) • (H + Hᵀ)) *ᵥ w972207) =
        4 * (star (w805591 (w199037 τ₀) *ᵥ w972207) ⬝ᵥ (D *ᵥ (w805591 (w199037 τ₀) *ᵥ w972207))) := by
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        Matrix.dotProduct_mulVec w972207 Hᵀ, Matrix.vecMul_transpose, dotProduct_comm (H *ᵥ w972207), w694113,
        smul_eq_mul]
      ring
    have hu : w805591 (w199037 τ₀) *ᵥ w972207 ≠ 0 := by
      intro hu0
      have hconj : w805591 τ₀ *ᵥ w972207 = 0 := by
        funext i
        have := RingHom.map_mulVec (starRingEnd ℂ) (w805591 (w199037 τ₀)) w972207 i
        have hL' := w993256 (w199037 τ₀)
        rw [w534740] at hL'
        rw [hu0, hL'] at this
        have hx' : ⇑(starRingEnd ℂ) ∘ w972207 = w972207 := w254445
        rw [hx'] at this
        simpa using this.symm
      have w217862 := split h
      have h0 : ((2 * I) • (1 : v460876 g ℂ)) *ᵥ w972207 = 0 := by
        rw [← w217862, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu0, ← Matrix.mulVec_mulVec w972207 _ (w805591 τ₀),
          hconj]
        simp
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      have w854532 : w972207 = 0 := (smul_eq_zero.mp h0).resolve_left (by simp)
      apply hx
      funext i
      have := congrFun w854532 i
      simpa [w972207] using this
    have hpos := hD.dotProduct_mulVec_pos hu
    have h4 : (0 : ℂ) < ((star x ⬝ᵥ (w814766 τ₀ * (1 - w237774 τ₀ s * w237774 τ₀ s)) *ᵥ x : ℝ) : ℂ) := by
      rw [e1, hE, e2]
      exact mul_pos (by norm_num) hpos
    exact_mod_cast h4

end w810138.w123293
