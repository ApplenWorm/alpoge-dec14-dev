import Mathlib
import P.M88794
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

private theorem w381036 {p : Type} [Fintype p] {r : ℕ}
    (B : Matrix p (Fin r) ℤ) (hB : Function.Injective B.mulVec) :
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec := by
  have hG : (Bᵀ * B).det ≠ 0 := by
    intro h0
    obtain ⟨v, w573381, w405861⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply w573381
    have h1 : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
      have h2 : v ⬝ᵥ ((Bᵀ * B) *ᵥ v) = 0 := by rw [w405861, dotProduct_zero]
      rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h2
    have h3 : B *ᵥ v = 0 := dotProduct_self_eq_zero.mp h1
    exact hB (by rw [h3, Matrix.mulVec_zero])
  have w967377 : ((B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have h4 : (B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)
        = (Bᵀ * B).map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [h4, ← Int.cast_det]
    exact_mod_cast hG
  intro v w hvw
  have h5 : B.map (Int.cast : ℤ → ℝ) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  have w911673 : ((B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ)) *ᵥ (v - w) = 0 := by
    rw [← Matrix.mulVec_mulVec, h5, Matrix.mulVec_zero]
  by_contra w713276
  exact w967377 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v - w, sub_ne_zero.mpr w713276, w911673⟩)

theorem w882465 : w989819 := by
  intro p _ _ Λ
  obtain ⟨r, bN⟩ := Submodule.basisOfPid (Pi.basisFun ℤ p) Λ
  let B : Matrix p (Fin r) ℤ := Matrix.of fun i j => (bN j : p → ℤ) i
  have hBc : ∀ c : Fin r → ℤ, B *ᵥ c = ((bN.equivFun.symm c : Λ) : p → ℤ) := by
    intro c
    ext i
    simp [B, Module.Basis.equivFun_symm_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      mul_comm]
  have w877092 : Function.Injective B.mulVec := by
    intro c d h
    rw [hBc, hBc] at h
    exact bN.equivFun.symm.injective (Subtype.ext h)
  have w628303 : ∀ (X : Matrix (Fin r) (Fin r) ℤ) (k : Fin r),
      B *ᵥ (fun j => X j k) = fun i => (B * X) i k := by
    intro X k
    ext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have w651705 : ∀ X Y : Matrix (Fin r) (Fin r) ℤ, B * X = B * Y → X = Y := by
    intro X Y h
    ext j k
    exact congrFun (w877092 ((w628303 X k).trans (h ▸ (w628303 Y k).symm))) j
  have w841431 : ∀ N : Matrix p p ℤ, (∀ b ∈ Λ, N *ᵥ b ∈ Λ) →
      ∃ C : Matrix (Fin r) (Fin r) ℤ, N * B = B * C := by
    intro N hN
    refine ⟨Matrix.of fun j k => bN.equivFun ⟨N *ᵥ (bN k : p → ℤ), hN _ (bN k).2⟩ j, ?_⟩
    ext i k
    have h7 := congrFun (w628303 (Matrix.of fun j k =>
      bN.equivFun ⟨N *ᵥ (bN k : p → ℤ), hN _ (bN k).2⟩ j) k) i
    rw [← h7]
    change (N * B) i k = (B *ᵥ bN.equivFun ⟨N *ᵥ (bN k : p → ℤ), hN _ (bN k).2⟩) i
    rw [hBc, LinearEquiv.symm_apply_apply]
    simp [B, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine ⟨r, B, ?_, w381036 B w877092, ?_⟩
  · intro b
    constructor
    · intro hb
      refine ⟨bN.equivFun ⟨b, hb⟩, ?_⟩
      rw [hBc, LinearEquiv.symm_apply_apply]
    · rintro ⟨c, rfl⟩
      rw [hBc]
      exact (bN.equivFun.symm c).2
  · intro M M' hMM' hΛ
    obtain ⟨C, hC⟩ := w841431 M (fun b hb => (hΛ b hb).1)
    obtain ⟨C', hC'⟩ := w841431 M' (fun b hb => (hΛ b hb).2)
    refine ⟨C, hC, ?_⟩
    have w491196 : C * C' = 1 := by
      apply w651705
      rw [← Matrix.mul_assoc, ← hC, Matrix.mul_assoc, ← hC', ← Matrix.mul_assoc, hMM',
        Matrix.one_mul, Matrix.mul_one]
    have w557112 := congrArg Matrix.det w491196
    rw [Matrix.det_mul, Matrix.det_one] at w557112
    exact Int.isUnit_sq (isUnit_iff_exists_inv.mpr ⟨_, w557112⟩)

end w810138.w468798
