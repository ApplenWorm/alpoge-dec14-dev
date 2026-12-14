import Mathlib
import P.M24072
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

open scoped Kronecker

variable {g : ℕ}

private def w741098 (T : v460876 g ℝ) : v460876 g ℝ := -(Matrix.J (Fin g) ℝ * T)

private def w101168 (T : v460876 g ℝ) : v460876 g ℝ := -(T * Matrix.J (Fin g) ℝ)

private def w110439 (i k : w768082 g) : MvPolynomial (w768082 g × w768082 g) ℝ :=
  -∑ m, MvPolynomial.C (Matrix.J (Fin g) ℝ i m) * MvPolynomial.X (m, k)

private def w803879 (l j : w768082 g) : MvPolynomial (w768082 g × w768082 g) ℝ :=
  -∑ m, MvPolynomial.X (l, m) * MvPolynomial.C (Matrix.J (Fin g) ℝ m j)

private def w550206 (a b : w768082 g × w768082 g) : MvPolynomial (w768082 g × w768082 g) ℝ :=
  w110439 a.1 b.1 * w803879 b.2 a.2

private theorem w888067 (T : v460876 g ℝ) :
    w061024 w550206 T = w741098 T ⊗ₖ (w101168 T)ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [w061024, w550206, w110439, w803879, of_apply, map_mul, map_neg, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, kroneckerMap_apply, transpose_apply, w741098,
    w101168, Matrix.neg_apply, Matrix.mul_apply]

private def w794360 (g : ℕ) : w467740 g →* Matrix (w768082 g × w768082 g) (w768082 g × w768082 g) ℤ where
  toFun γ := γ.1 ⊗ₖ (γ⁻¹).1ᵀ
  map_one' := by simp
  map_mul' γ δ := by
    rw [_root_.mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul, transpose_mul, mul_kronecker_mul]

private def w700665 (g : ℕ) : v460876 g ℝ →ₗ[ℝ] Matrix (w768082 g × w768082 g) (w768082 g × w768082 g) ℝ where
  toFun a := a ⊗ₖ 1 - 1 ⊗ₖ aᵀ
  map_add' a b := by
    simp only [add_kronecker, transpose_add, kronecker_add]
    abel
  map_smul' r a := by
    simp only [smul_kronecker, transpose_smul, kronecker_smul, RingHom.id_apply, smul_sub]

private theorem w703695 (γ : w467740 g) (b : v460876 g ℤ) :
    w794360 g γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2 := by
  funext e
  simp only [w794360, MonoidHom.coe_mk, OneHom.coe_mk, mulVec, dotProduct, kroneckerMap_apply,
    transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem w344310 (a b : v460876 g ℝ) :
    w700665 g a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2 := by
  funext e
  simp only [w700665, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, Matrix.sub_apply,
    kroneckerMap_apply, transpose_apply, one_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.mem_univ, ite_true, Finset.sum_const_zero]
  simp only [mul_comm]

private theorem w276851 (T : v460876 g ℝ) (hT : w196211 T) :
    (w741098 T ⊗ₖ (w101168 T)ᵀ).PosDef := by
  obtain ⟨hsq, -, hpos⟩ := hT
  have w842435 : (w741098 T).PosDef := hpos
  have hmul : w741098 T * w101168 T = 1 := by
    simp only [w741098, w101168, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, J_squared, neg_neg]
  rw [← Matrix.inv_eq_right_inv hmul]
  exact w842435.kronecker w842435.inv.transpose

private theorem w541288 (γ : w467740 g) :
    (w794360 g γ).map (Int.cast : ℤ → ℝ) = w154094 ℝ γ ⊗ₖ (w154094 ℝ γ⁻¹)ᵀ := by
  ext a b
  simp [w794360, w154094]

private theorem w232605 (γ : w467740 g) : w154094 ℝ γ ∈ symplecticGroup (Fin g) ℝ := by
  have w513829 : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply]
  rw [SymplecticGroup.mem_iff]
  have h := congrArg (fun M => M.map (Int.cast : ℤ → ℝ)) (SymplecticGroup.mem_iff.mp γ.2)
  simpa [w154094, Matrix.map_mul_intCast, transpose_map, w513829] using h

private theorem w429169 (γ : w467740 g) : w154094 ℝ γ⁻¹ * w154094 ℝ γ = 1 := by
  simp only [w154094]
  rw [← Matrix.map_mul_intCast, ← Submonoid.coe_mul, inv_mul_cancel]
  simp

private theorem w882619 (A C T : v460876 g ℝ) (hCA : C * A = 1)
    (hA : Aᵀ * Matrix.J (Fin g) ℝ * A = Matrix.J (Fin g) ℝ)
    (hC : C * Matrix.J (Fin g) ℝ * Cᵀ = Matrix.J (Fin g) ℝ) :
    (A ⊗ₖ Cᵀ)ᵀ * (w741098 (A * T * C) ⊗ₖ (w101168 (A * T * C))ᵀ) * (A ⊗ₖ Cᵀ) =
      w741098 T ⊗ₖ (w101168 T)ᵀ := by
  rw [← kroneckerMap_transpose, transpose_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul]
  congr 1
  · simp only [w741098, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show Aᵀ * (Matrix.J (Fin g) ℝ * (A * T * C)) * A =
        Aᵀ * Matrix.J (Fin g) ℝ * A * T * (C * A) by simp only [Matrix.mul_assoc], hA, hCA,
      Matrix.mul_one]
  · rw [show C * (w101168 (A * T * C))ᵀ * Cᵀ = (C * w101168 (A * T * C) * Cᵀ)ᵀ by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]]
    congr 1
    simp only [w101168, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show C * (A * T * C * Matrix.J (Fin g) ℝ) * Cᵀ =
        C * A * T * (C * Matrix.J (Fin g) ℝ * Cᵀ) by simp only [Matrix.mul_assoc], hCA, hC,
      Matrix.one_mul]

private theorem w758332 (γ : w467740 g) (T : v460876 g ℝ) :
    ((w794360 g γ).map (Int.cast : ℤ → ℝ))ᵀ * w061024 w550206 (w919917 ℝ γ T) *
      (w794360 g γ).map (Int.cast : ℤ → ℝ) = w061024 w550206 T := by
  rw [w541288, w888067, w888067]
  exact w882619 _ _ T (w429169 γ) (SymplecticGroup.mem_iff'.mp (w232605 γ))
    (SymplecticGroup.mem_iff.mp (w232605 γ⁻¹))

private theorem w997960 (F : w541248 g → v460876 g ℝ) (v w : w541248 g)
    (hF : ∀ a b, DifferentiableAt ℝ (fun y => F y a b) v) :
    w069117 ℝ (fun y => w741098 (F y) ⊗ₖ (w101168 (F y))ᵀ) v w =
      w741098 (w069117 ℝ F v w) ⊗ₖ (w101168 (F v))ᵀ + w741098 (F v) ⊗ₖ (w101168 (w069117 ℝ F v w))ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [w069117, of_apply, kroneckerMap_apply, transpose_apply, w741098, w101168,
    Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply]
  have h1 : HasFDerivAt (fun y => -∑ m, Matrix.J (Fin g) ℝ i m * F y m k)
      (-∑ m, Matrix.J (Fin g) ℝ i m • fderiv ℝ (fun y => F y m k) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF m k).hasFDerivAt.const_mul (Matrix.J (Fin g) ℝ i m)).neg
  have h2 : HasFDerivAt (fun y => -∑ m, F y l m * Matrix.J (Fin g) ℝ m j)
      (-∑ m, Matrix.J (Fin g) ℝ m j • fderiv ℝ (fun y => F y l m) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF l m).hasFDerivAt.mul_const (Matrix.J (Fin g) ℝ m j)).neg
  rw [HasFDerivAt.fderiv (f := fun y => (-∑ m, Matrix.J (Fin g) ℝ i m * F y m k) *
    -∑ m, F y l m * Matrix.J (Fin g) ℝ m j) (h1.mul h2)]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  simp only [mul_comm]
  ring

private theorem w264402 (T D : v460876 g ℝ) (hsq : T * T = -1) (hD : D * T + T * D = 0) :
    w741098 D ⊗ₖ (w101168 T)ᵀ + w741098 T ⊗ₖ (w101168 D)ᵀ =
      w741098 T ⊗ₖ (w101168 T)ᵀ * w700665 g (-(T * D)) := by
  have w375064 : w741098 T * -(T * D) = w741098 D := by
    simp only [w741098, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]
  have w730030 : -(T * D) * w101168 T = -w101168 D := by
    have w432260 : D * T = -(T * D) := eq_neg_of_add_eq_zero_left hD
    simp only [w101168, neg_mul_neg, neg_neg]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D T, w432260, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc T (T * D), ← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul, neg_neg]
  simp only [w700665, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sub, ← mul_kronecker_mul,
    Matrix.mul_one]
  rw [w375064, ← transpose_mul, w730030]
  ext a b
  simp [kroneckerMap_apply]

theorem w573234 : w980366 := by
  intro _ hJ1 _ w846345 w984489 g
  refine ⟨{ ρ := w794360 g, w832235 := w700665 g, Hp := w550206, pos := ?_, inv := ?_, w107538 := ?_ },
    w703695, w344310⟩
  · intro v w573381
    rw [w888067]
    exact w276851 _ (hJ1 g (sym v) w573381).2.1
  · intro γ v w573381
    rw [((w846345 g).2.2 γ).2 v w573381]
    exact w758332 γ (w990159 v)
  · intro v w573381 w
    obtain ⟨hI, hpp⟩ := w984489 g v w573381 w
    have hsq : w990159 v * w990159 v = -1 := (hJ1 g (sym v) w573381).2.1.1
    have hD : w069117 ℝ w990159 v w * w990159 v + w990159 v * w069117 ℝ w990159 v w = 0 := by
      simpa [pp, LinearMap.mem_ker] using hpp
    have hdiff : ∀ a b, DifferentiableAt ℝ (fun y => w990159 y a b) v := fun a b =>
      ((w846345 g).2.1 a b v w573381).differentiableAt
    simp_rw [w888067]
    rw [w997960 w990159 v w hdiff, hI]
    exact w264402 _ _ hsq hD

end w810138.w468798
