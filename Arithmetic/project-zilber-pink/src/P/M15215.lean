import Mathlib
import P.M24072
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

private theorem w725650 {n : Type} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace ∧ ((X * Y).trace = 0 → Y = 0) := by
  obtain ⟨m, v, w573381⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX.posSemidef
  have w220495 : ∀ i, (vecMulVec (v i) (star (v i)) * Y).trace = star (v i) ⬝ᵥ Y *ᵥ v i := by
    intro i
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
  have w592256 : (X * Y).trace = ∑ i, star (v i) ⬝ᵥ Y *ᵥ v i := by
    rw [w573381, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => w220495 i
  have hnn : ∀ i, 0 ≤ star (v i) ⬝ᵥ Y *ᵥ v i := fun i => hY.dotProduct_mulVec_nonneg _
  refine ⟨w592256 ▸ Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
  rw [w592256, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i] at h0
  have w082042 : ∀ i, Y *ᵥ v i = 0 := fun i =>
    hY.dotProduct_mulVec_zero_iff.mp (h0 i (Finset.mem_univ _))
  have hYX : Y * X = 0 := by
    rw [w573381, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    ext a b
    have := congrFun (w082042 i) a
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply, ← mul_assoc, ← Finset.sum_mul,
      this, zero_mul]
  have w815779 : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
  calc Y = Y * X * X⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv X w815779, Matrix.mul_one]
    _ = 0 := by rw [hYX, Matrix.zero_mul]

private theorem w740397 {p r : Type} [Fintype p] [Fintype r]
    {H : Matrix p p ℝ} (hH : H.PosDef) {D : Matrix p r ℝ} (hD : Dᵀ * H * D = 0) : D = 0 := by
  have w573381 : ∀ x : r → ℝ, D *ᵥ x = 0 := by
    intro x
    by_contra hx
    have hpos := hH.dotProduct_mulVec_pos hx
    have w579418 : star (D *ᵥ x) ⬝ᵥ H *ᵥ (D *ᵥ x) = x ⬝ᵥ (Dᵀ * H * D) *ᵥ x := by
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Dᵀ, vecMul_transpose]
    rw [w579418, hD, zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  ext i j
  classical
  have := congrFun (w573381 (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

theorem w472929 : w964236 := by
  intro p r _ _ _ _ H A B hH w279836 hB
  have w757326 : Hᵀ = H := by
    have h := hH.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have w552858 : Aᵀ * H = H * A := by
    have h : (H * A)ᵀ = H * A := w279836
    rwa [transpose_mul, w757326] at h
  obtain ⟨G, w281082⟩ : ∃ G, G = Bᵀ * H * B := ⟨_, rfl⟩
  have hG : G.PosDef := by
    have h := hH.conjTranspose_mul_mul_same hB
    rwa [conjTranspose_eq_transpose_of_trivial, ← w281082] at h
  have w690464 : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  have w112793 : Gᵀ = G := by rw [w281082, transpose_mul, transpose_mul, w757326, transpose_transpose, Matrix.mul_assoc]
  have w563517 : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, w112793]
  obtain ⟨P, w799076⟩ : ∃ P, P = w314679 H B := ⟨_, rfl⟩
  have hP : P = B * G⁻¹ * Bᵀ * H := by rw [w799076, w281082]; rfl
  rw [← w799076]
  have w717890 : P * P = P := by
    calc P * P = B * (G⁻¹ * (Bᵀ * H * B)) * G⁻¹ * Bᵀ * H := by
          rw [hP]; simp only [Matrix.mul_assoc]
      _ = P := by rw [← w281082, nonsing_inv_mul G w690464, Matrix.mul_one, hP]
  have w910166 : Pᵀ * H = H * P := by
    rw [hP]
    simp only [transpose_mul, transpose_transpose, w757326, w563517, Matrix.mul_assoc]
  obtain ⟨Q, w880091⟩ : ∃ Q, Q = 1 - P := ⟨_, rfl⟩
  rw [← w880091]
  have w103664 : Qᵀ * H = H * Q := by
    rw [w880091, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, w910166,
      Matrix.one_mul, Matrix.mul_one]
  have w038899 : Q * Q = Q := by
    calc Q * Q = 1 - P - P + P * P := by rw [w880091]; noncomm_ring
      _ = Q := by rw [w717890, w880091]; abel
  obtain ⟨D, w134855⟩ : ∃ D, D = Q * A * B := ⟨_, rfl⟩
  have hY : Dᵀ * H * D = Bᵀ * H * A * Q * A * B := by
    calc Dᵀ * H * D = Bᵀ * Aᵀ * (Qᵀ * H) * Q * A * B := by
          rw [w134855]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * (Aᵀ * H) * (Q * Q) * A * B := by rw [w103664]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * H * A * Q * A * B := by rw [w552858, w038899]; simp only [Matrix.mul_assoc]
  have w592256 : (P * A * Q * A).trace = (G⁻¹ * (Dᵀ * H * D)).trace := by
    rw [hY, hP, show B * G⁻¹ * Bᵀ * H * A * Q * A = B * (G⁻¹ * Bᵀ * H * A * Q * A) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have w979692 : (Dᵀ * H * D).PosSemidef := by
    have h := hH.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨hnn, w579418⟩ := w725650 hG.inv w979692
  refine ⟨w592256 ▸ hnn, fun h0 => ⟨G⁻¹ * Bᵀ * H * A * B, ?_⟩⟩
  have hD0 : D = 0 := w740397 hH (w579418 (w592256 ▸ h0))
  have hAB : A * B = P * A * B := by
    have h : (1 - P) * A * B = 0 := by rw [← w880091, ← w134855, hD0]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h
  rw [hAB, hP]
  simp only [Matrix.mul_assoc]

end w810138.w468798
