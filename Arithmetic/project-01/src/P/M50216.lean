import P.M33543
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)

open scoped MatrixOrder in
theorem w259728 {n : Type} [Fintype n] [DecidableEq n] {H S : Matrix n n ℝ} (hH : H.PosDef) (hS : S.PosSemidef) :
    0 ≤ (H * S).trace ∧ ((H * S).trace = 0 → S = 0) := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  have h := hH.posSemidef.mul_mul_conjTranspose_same C
  rw [← Matrix.mul_assoc, trace_mul_cycle, star_eq_conjTranspose]
  refine ⟨h.trace_nonneg, fun h0 => ?_⟩
  have h1 := h.trace_eq_zero_iff.1 h0
  have h2 : C = 0 := by
    ext i j
    by_contra w713276
    have h3 := hH.dotProduct_mulVec_pos (x := C i) fun e => w713276 (congrFun e j)
    have h4 : (C * H * Cᴴ) i i = star (C i) ⬝ᵥ H *ᵥ C i := by
      rw [Matrix.mul_assoc]
      rfl
    rw [← h4, h1] at h3
    exact lt_irrefl _ h3
  rw [h2, Matrix.mul_zero]

theorem w602365 : w837757 := by
  intro V _ _ Q θ φ n x N G A hsym hpos hcomm hN hli hst w091380
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hst j)
  let Θ : Matrix (Fin n) (Fin n) ℝ := of fun k j => c j k
  have w500635 : ∀ u, θ (φ u) = φ (θ u) := fun u => LinearMap.congr_fun hcomm u
  let w779923 : (Fin n → V) → Matrix (Fin n) (Fin n) ℝ := fun y => of fun i j => Q (y i) (θ (y j))
  have hP : G * Θ = w779923 x := by
    ext i j
    simp only [w779923, Θ, Matrix.mul_apply, of_apply, ← hc j, map_sum, map_smul, smul_eq_mul, (w091380 _ _).1, mul_comm]
  have hS : A * Θ = w779923 fun i => φ (x i) := by
    ext i j
    simp only [w779923, Θ, Matrix.mul_apply, of_apply, w500635, ← hc j, map_sum, map_smul, smul_eq_mul, (w091380 _ _).2, mul_comm]
  have w760975 : ∀ y, (w779923 y).IsHermitian := fun y => by
    ext i j
    exact hsym _ _
  have hq : ∀ y (t : Fin n → ℝ), star t ⬝ᵥ w779923 y *ᵥ t = Q (∑ i, t i • y i) (θ (∑ i, t i • y i)) := fun y t => by
    rw [map_sum Q, LinearMap.sum_apply]
    simp only [w779923, dotProduct, mulVec, of_apply, map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnn : ∀ u, 0 ≤ Q u (θ u) := fun u => by
    by_cases h : u = 0
    · simp [h]
    · exact (hpos u h).le
  have p1 : (w779923 x).PosDef := .of_dotProduct_mulVec_pos (w760975 x) fun t ht => by
    rw [hq]
    exact hpos _ fun h => ht (funext (Fintype.linearIndependent_iff.1 hli t h))
  have p2 : (w779923 fun i => φ (x i)).PosSemidef := .of_dotProduct_mulVec_nonneg (w760975 _) fun t => by
    rw [hq]
    exact hnn _
  have w042049 : (N • w779923 x - w779923 fun i => φ (x i)).PosSemidef := .of_dotProduct_mulVec_nonneg
    (IsHermitian.sub (by rw [IsHermitian, conjTranspose_smul, star_trivial, (w760975 x).eq]) (w760975 _)) fun t => by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hq, hq, smul_eq_mul, sub_nonneg]
      simpa only [map_sum φ, map_smul φ] using hN (∑ i, t i • x i)
  have d1 := p1.det_pos.ne'
  have d2 := d1
  rw [← hP, det_mul, mul_ne_zero_iff] at d2
  have e1 : G.adjugate = G.det • G⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ d2.1.isUnit, one_smul]
  have e2 : (G⁻¹ * A).trace = ((w779923 x)⁻¹ * w779923 fun i => φ (x i)).trace := by
    rw [← hP, ← hS, Matrix.mul_inv_rev, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
      mul_nonsing_inv _ d2.2.isUnit, Matrix.one_mul]
  obtain ⟨t1, t2⟩ := w259728 p1.inv p2
  have w823203 := (w259728 p1.inv w042049).1
  rw [Matrix.mul_sub, Matrix.mul_smul, nonsing_inv_mul _ d1.isUnit, trace_sub, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul] at w823203
  rw [e1, Matrix.smul_mul, trace_smul, smul_eq_mul, e2]
  by_cases h0 : ((w779923 x)⁻¹ * w779923 fun i => φ (x i)).trace = 0
  · refine Or.inl fun i => ?_
    by_contra h
    exact (hpos _ h).ne' (congrFun (congrFun (t2 h0) i) i)
  · refine Or.inr ⟨mul_ne_zero d2.1 h0, ?_⟩
    rw [abs_mul, abs_of_nonneg t1, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end w810138.w527224
