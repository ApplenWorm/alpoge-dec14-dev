import Mathlib
import P.M67464
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798.w271790
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
variable {G g r : ℕ}

def w899098 (i j : Fin G) : w612121 G := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem w456295 (v : w541248 G) (i j : Fin G) : sym v i j = v (w899098 i j) := by
  unfold sym w899098; rw [of_apply]; split_ifs <;> rfl
theorem w143684 (v : w541248 G) : (sym v).IsSymm := by
  ext i j
  rw [transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.2 h]
  · rfl
  · simp [sym, h.le, not_le.2 h]
theorem w809892 {τ : w300491 G} (h : τ.IsSymm) : sym (w074208 τ) = τ := by
  ext i j
  unfold sym; rw [of_apply]; split_ifs
  · rfl
  · exact h.apply i j
theorem w880025 (v w : w541248 G) (c : ℂ) : sym (v + c • w) = sym v + c • sym w := by
  ext i j; simp [w456295]

section w166170
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def v541060 (f : E → Matrix m n ℝ) (x : E) (f' : E → Matrix m n ℝ) : Prop := w906474 ℝ f {x} ∧ ∀ z, w069117 ℝ f x z = f' z
theorem v541060.mk' {f f' : E → Matrix m n ℝ} (h : ∀ i j, AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j) : v541060 f x f' :=
  ⟨fun i j _ hy => hy ▸ (h i j).1, fun z => by ext i j; exact (h i j).2 z⟩
theorem v541060.v602622 {f f' : E → Matrix m n ℝ} (h : v541060 f x f') (i j) : AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j := ⟨h.1 i j x rfl, fun z => congrFun₂ (h.2 z) i j⟩
theorem v541060.add {f f' k k' : E → Matrix m n ℝ} (h : v541060 f x f') (h' : v541060 k x k') :
    v541060 (fun y => f y + k y) x fun z => f' z + k' z := v541060.mk' fun i j =>
  ⟨(h.v602622 i j).1.add (h'.v602622 i j).1, fun z => by
    rw [Matrix.add_apply, ← (h.v602622 i j).2, ← (h'.v602622 i j).2]
    exact congrArg (· z) (fderiv_fun_add (h.v602622 i j).1.differentiableAt (h'.v602622 i j).1.differentiableAt)⟩
theorem v541060.smul {f f' : E → Matrix m n ℝ} (h : v541060 f x f') (c : ℝ) : v541060 (fun y => c • f y) x fun z => c • f' z :=
  v541060.mk' fun i j => ⟨(analyticAt_const (v := c)).mul (h.v602622 i j).1, fun z => by
    rw [Matrix.smul_apply, ← (h.v602622 i j).2]
    exact congrArg (· z) (fderiv_fun_const_smul (h.v602622 i j).1.differentiableAt c)⟩
theorem v541060.v480196 {f f' : E → Matrix m n ℝ} (h : v541060 f x f') : v541060 (fun y => -f y) x fun z => -f' z := by
  simpa using h.smul (-1)
theorem v541060.v121055 {f f' k k' : E → Matrix m n ℝ} (h : v541060 f x f') (h' : v541060 k x k') :
    v541060 (fun y => f y - k y) x fun z => f' z - k' z := by simpa only [sub_eq_add_neg] using h.add h'.v480196
theorem v541060.v159054 {f f' : E → Matrix m n ℝ} (h : v541060 f x f') : v541060 (fun y => (f y)ᵀ) x fun z => (f' z)ᵀ :=
  v541060.mk' fun i j => h.v602622 j i
theorem v541060.w581994 {f f' : E → Matrix l n ℝ} {k k' : E → Matrix m n ℝ} (h : v541060 f x f') (h' : v541060 k x k') :
    v541060 (fun y => fromRows (f y) (k y)) x fun z => fromRows (f' z) (k' z) := v541060.mk' fun i j => by
  rcases i with i | i
  exacts [h.v602622 i j, h'.v602622 i j]
theorem v541060.mul (u1 : w383021) [Fintype m] {f f' : E → Matrix l m ℝ} {k k' : E → Matrix m n ℝ} (h : v541060 f x f') (h' : v541060 k x k') :
    v541060 (fun y => f y * k y) x fun z => f' z * k x + f x * k' z :=
  have a := (u1 ℝ E {x}).1 l m n f k h.1 h'.1
  ⟨a.1, fun z => by rw [a.2 x rfl, h.2, h'.2]⟩
theorem v541060.v308409 (u1 : w383021) (w780697 : w851666) [Fintype n] [DecidableEq n] {f f' : E → Matrix n n ℝ} (h : v541060 f x f')
    (h0 : (f x).det ≠ 0) : v541060 (fun y => (f y)⁻¹) x fun z => -((f x)⁻¹ * f' z * (f x)⁻¹) :=
  ⟨((u1 ℝ E {x}).2.2 n f h.1).2.2 fun _ hy => hy ▸ h0, fun z => by rw [(w780697 ℝ E n f x z h.1 h0).1, h.2]⟩
end w166170

theorem w869898 {m n : Type} (a : m → Fin G) (b : n → Fin G) (φ : ℂ →L[ℝ] ℝ) (x : w541248 G) :
    v541060 (fun y : w541248 G => ((sym y).submatrix a b).map φ) x fun y => ((sym y).submatrix a b).map φ := v541060.mk' fun i j => by
  have e : (fun y : w541248 G => ((sym y).submatrix a b).map φ i j) =
      φ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : w612121 G => ℂ) (w899098 (a i) (b j))) :=
    funext fun y => congrArg φ (w456295 y _ _)
  refine ⟨e ▸ ContinuousLinearMap.analyticAt _ x, fun z => ?_⟩
  rw [e, ContinuousLinearMap.fderiv]; exact (congrFun e z).symm
theorem w250937 {m n : Type} (a : m → Fin G) (b : n → Fin G) (z : w541248 G) :
    ((sym (I • z)).submatrix a b).map re = -((sym z).submatrix a b).map im ∧
      ((sym (I • z)).submatrix a b).map im = ((sym z).submatrix a b).map re := by
  constructor <;> ext i j <;> simp [w456295]
theorem w660454 (T : w300491 (g + r)) :
    (w833695 T).map re = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map re + (2 : ℝ)⁻¹ •
      ((-(((v918804 T).map im)⁻¹ * (w476996 T).map im))ᵀ * (w476996 T).map re +
        ((w476996 T).map re)ᵀ * (-(((v918804 T).map im)⁻¹ * (w476996 T).map im))) ∧
    (w833695 T).map im = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map im + (2 : ℝ)⁻¹ •
      ((-(((v918804 T).map im)⁻¹ * (w476996 T).map im))ᵀ * (w476996 T).map im +
        ((w476996 T).map im)ᵀ * (-(((v918804 T).map im)⁻¹ * (w476996 T).map im))) := by
  unfold w833695 w340883
  rw [toRows₂_fromRows, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by simp]
  generalize -(((v918804 T).map im)⁻¹ * (w476996 T).map im) = u
  constructor <;> ext i j <;>
    simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, v708981, smul_eq_mul, add_re, add_im, re_ofReal_mul,
      im_ofReal_mul, re_sum, im_sum, re_mul_ofReal, im_mul_ofReal]

theorem v784864 {X Y w428320 X' Y' : Matrix (Fin g) (Fin g) ℝ} {A B A' B' : Matrix (Fin g) (Fin r) ℝ} (P' : w599178 r ℝ)
    (h : ∀ M : Matrix (Fin g) (Fin r) ℝ, Y * (w428320 * M) = M) (hX : Xᵀ = X) (hX' : X'ᵀ = X') (hY : w428320ᵀ = w428320) :
    fromRows (-B' - (-Y' * (w428320 * B) + X * (-(w428320 * X' * w428320) * B + w428320 * A'))) (-(-(w428320 * X' * w428320) * B + w428320 * A')) =
      -(fromBlocks (X * w428320) (-(Y + X * w428320 * X)) w428320 (-(w428320 * X)) *
        fromRows (A' - (X' * (w428320 * B) + X * (-(w428320 * Y' * w428320) * B + w428320 * B'))) (-(-(w428320 * Y' * w428320) * B + w428320 * B'))) ∧
    P' + (2 : ℝ)⁻¹ • ((-(-(w428320 * X' * w428320) * B + w428320 * A'))ᵀ * B + (-(w428320 * B))ᵀ * A' +
        (A'ᵀ * -(w428320 * B) + Bᵀ * -(-(w428320 * X' * w428320) * B + w428320 * A'))) =
      P' + (2 : ℝ)⁻¹ • ((-(-(w428320 * Y' * w428320) * B + w428320 * B'))ᵀ * A + (-(w428320 * B))ᵀ * A' +
        (A'ᵀ * -(w428320 * B) + Aᵀ * -(-(w428320 * Y' * w428320) * B + w428320 * B'))) - (2 : ℝ)⁻¹ • w601501 (fromRows (A - X * (w428320 * B)) (-(w428320 * B)))
        (fromRows (A' - (X' * (w428320 * B) + X * (-(w428320 * Y' * w428320) * B + w428320 * B'))) (-(-(w428320 * Y' * w428320) * B + w428320 * B'))) := by
  constructor
  · rw [fromBlocks_mul_fromRows, fromRows_neg, fromRows_ext_iff]
    constructor <;>
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, h] <;> abel
  · generalize -(w428320 * Y' * w428320) * B + w428320 * B' = d
    rw [add_sub_assoc, ← smul_sub]
    refine congrArg (fun M => P' + (2 : ℝ)⁻¹ • M) ?_
    simp only [w601501, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
      Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_add, transpose_sub, transpose_mul, hX, hX', hY, neg_neg,
      neg_zero, Matrix.mul_zero]
    abel

theorem w079800 (y : w541248 (g + r)) : (v918804 (sym y)).IsSymm := (w143684 y).submatrix _
theorem w083829 (x : w541248 (g + r)) : AnalyticAt ℂ (fun y => w074208 (v918804 (sym y))) x := AnalyticAt.pi fun p => by
  simp only [w074208, v918804, submatrix_apply, w456295]
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w612121 (g + r) => ℂ) _).analyticAt x

theorem w383846 : w500975 := by
  intro u1 w780697 g r x hx
  have hd : ((v918804 (sym x)).map im).det ≠ 0 := hx.2.2.det_pos.ne'
  have hX := w869898 (Fin.castAdd r) (Fin.castAdd r) reCLM x
  have hY := w869898 (Fin.castAdd r) (Fin.castAdd r) imCLM x
  have hA := w869898 (Fin.castAdd r) (Fin.natAdd g) reCLM x
  have hB := w869898 (Fin.castAdd r) (Fin.natAdd g) imCLM x
  have hP := w869898 (Fin.natAdd g) (Fin.natAdd g) reCLM x
  have hQ := w869898 (Fin.natAdd g) (Fin.natAdd g) imCLM x
  rw [show (⇑reCLM : ℂ → ℝ) = re from rfl] at hX hA hP
  rw [show (⇑imCLM : ℂ → ℝ) = im from rfl] at hY hB hQ
  have hu := (hY.v308409 u1 w780697 hd).mul u1 hB
  have w573381 : v541060 (fun y => w340883 (sym y)) x _ := (hA.v121055 (hX.mul u1 hu)).w581994 hu.v480196
  have h1 := hP.add (((hu.v480196.v159054.mul u1 hA).add (hA.v159054.mul u1 hu.v480196)).smul 2⁻¹)
  have h2 := hQ.add (((hu.v480196.v159054.mul u1 hB).add (hB.v159054.mul u1 hu.v480196)).smul 2⁻¹)
  rw [funext fun y => (w660454 (sym y)).1, funext fun y => (w660454 (sym y)).2]
  refine ⟨w083829 x, w573381.1, h1.1, h2.1, fun z => ?_⟩
  rw [w573381.2, w573381.2]
  erw [h1.2, h2.2]
  simp only [(w250937 _ _ z).1, (w250937 _ _ z).2]
  refine v784864 _ (fun M => mul_nonsing_inv_cancel_left _ _ hd.isUnit) ((w079800 x).map re) ((w079800 z).map re) ?_
  rw [transpose_nonsing_inv]
  exact congrArg _ ((w079800 x).map im)

theorem w345936 {Y : Matrix (Fin (g + r)) (Fin (g + r)) ℝ} (hY : Y.PosDef) (N : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) :
    ((N.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ * (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ *
      N.submatrix (Fin.castAdd r) (Fin.natAdd g)).trace ≤ (Nᵀ * Y⁻¹ * N).trace := by
  have h0 : (Y.submatrix (Fin.castAdd r) (Fin.castAdd r)).PosDef := hY.submatrix (Fin.castAdd_injective g r)
  obtain ⟨E, e1⟩ : ∃ E : Matrix (Fin g) (Fin (g + r)) ℝ, ∀ {n : Type} (M : Matrix (Fin (g + r)) n ℝ),
      E * M = M.submatrix (Fin.castAdd r) id :=
    ⟨(1 : Matrix _ _ ℝ).submatrix (Fin.castAdd r) id, fun M => by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]⟩
  have hs : Yᵀ = Y := hY.1
  have e2 : E * (Y * Eᵀ) = Y.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
    conv_lhs => rw [← hs, ← transpose_mul, e1, e1]
    ext i j; exact congrFun₂ hs _ _
  have h1 := h0.inv
  have h2 : ∀ M : Matrix (Fin g) (Fin (g + r)) ℝ, E * (Y * (Eᵀ * ((Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ * M))) = M :=
    fun M => by rw [← Matrix.mul_assoc Y, ← Matrix.mul_assoc E, e2, mul_nonsing_inv_cancel_left _ _ h0.det_pos.ne'.isUnit]
  generalize (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ = K at h1 h2
  have hK : Kᵀ = K := h1.1
  have hi : Y⁻¹ᵀ = Y⁻¹ := hY.inv.1
  have a1 := (hY.posSemidef.conjTranspose_mul_mul_same ((Y⁻¹ - Eᵀ * K * E) * N)).trace_nonneg
  have a2 := h1.posSemidef.conjTranspose_mul_mul_same (E * N)
  rw [conjTranspose_eq_transpose_of_trivial] at a1 a2
  rw [show ((Y⁻¹ - Eᵀ * K * E) * N)ᵀ * Y * ((Y⁻¹ - Eᵀ * K * E) * N) = Nᵀ * Y⁻¹ * N - (E * N)ᵀ * K * (E * N) by
    simp only [transpose_mul, transpose_sub, transpose_transpose, hK, hi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2,
      mul_nonsing_inv_cancel_left _ _ hY.det_pos.ne'.isUnit, nonsing_inv_mul_cancel_left _ _ hY.det_pos.ne'.isUnit]
    abel, trace_sub, sub_nonneg] at a1
  refine le_trans ?_ a1
  rw [trace, trace, Fin.sum_univ_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => a2.diag_nonneg) (le_of_eq ?_)
  rw [e1]; rfl

theorem w954076 : w806324 := by
  intro g r T hT
  have h0 : ((v918804 T).map im).PosDef := hT.2.submatrix (Fin.castAdd_injective g r)
  have a1 := w345936 hT.2 (T.map re)
  have a2 := w345936 hT.2 (T.map im)
  rw [show (T.map re)ᵀ = T.map re from hT.1.map re] at a1
  rw [show (T.map im)ᵀ = T.map im from hT.1.map im, mul_nonsing_inv _ hT.2.det_pos.ne'.isUnit, Matrix.one_mul] at a2
  rw [w040329, toBlocks_fromBlocks₁₂, trace_neg, neg_neg, trace_add]
  refine le_trans (le_of_eq ?_) (add_le_add a2 a1)
  rw [← trace_add]
  have hX : ((v918804 T).map re)ᵀ = (v918804 T).map re := (hT.1.submatrix _).map re
  have hK : ((v918804 T).map im)⁻¹ᵀ = ((v918804 T).map im)⁻¹ := h0.inv.1
  have h := fun M : Matrix (Fin g) (Fin r) ℝ => mul_nonsing_inv_cancel_left _ M h0.det_pos.ne'.isUnit
  refine congrArg trace (show _ = ((w476996 T).map im)ᵀ * ((v918804 T).map im)⁻¹ * (w476996 T).map im +
    ((w476996 T).map re)ᵀ * ((v918804 T).map im)⁻¹ * (w476996 T).map re from ?_)
  simp only [w814766, w040329, w340883, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
    Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_sub, transpose_mul, hX, hK, h, neg_neg]
  abel

end w228282.w468798.w271790
