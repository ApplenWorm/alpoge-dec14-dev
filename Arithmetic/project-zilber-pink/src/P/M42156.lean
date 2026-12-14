import P.M10432
import P.M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.R
open Matrix w810138
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem w614638 (red : w399838.w930260.w883958) (w079641 : v972529) (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 3) w399838.w930260.w856118 fun (c : ℝ) => 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), w654877 c ((w163463 P.1)ᵀ * Q * w163463 P.1) χ := by
  refine (red n).v817128 fun c ⟨hc, H⟩ => ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := w994896.w982392 hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have w485854 := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ w499241 n :=
    ⟨((show (t • Q).IsSymm from w485854.1).map _).smul _, im.symm ▸ w485854⟩
  obtain ⟨γ, ⟨w419095, w864074⟩, r1, r2, w080042, -⟩ := H _ hτ
  have x := (w994896.w093076 w079641 γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((w810138.v089970 γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := w864074.1
  generalize w810138.v089970 γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show w994896.w093127 (fromBlocks A B C D) = fromBlocks (w163463 A) (w163463 B) (w163463 C) (w163463 D) from fromBlocks_map _ _ _ _ _,
    w040329, w040329, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at w080042
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have w292639 := w864074.det_pos.ne'.isUnit
  have s1 : w163463 B * (w163463 C)ᵀ + -(w163463 A * (w163463 D)ᵀ) = -1 := by
    have := congrArg w994896.w093127 sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : w163463 D * (w163463 C)ᵀ + -(w163463 C * (w163463 D)ᵀ) = 0 := by
    have := congrArg w994896.w093127 sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : w163463 D * (t • Q)⁻¹ * (w163463 D)ᵀ + w163463 C * (t • Q) * (w163463 C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (w163463 D)ᵀ - x.2.2.2 * (w163463 C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ w163463 C i j ^ 2 := by
      simpa [w163463] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => w163463 C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (w163463 C i))
    have a3 : 0 ≤ (w163463 D * (t • Q)⁻¹ * (w163463 D)ᵀ) i i := (w485854.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have w560602 : (w163463 C * (t • Q) * (w163463 C)ᵀ) i i = t * (w163463 C i ⬝ᵥ Q *ᵥ w163463 C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have w531508 := congrFun (congrFun S i) i
    have w142267 := w080042 (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ w292639, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at w142267
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans w142267
    rw [Matrix.add_apply, w560602] at w531508
    have w955566 : t * l ≤ Y⁻¹ i i := by nlinarith
    have w595379 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left w955566 (mul_nonneg (sq_nonneg c) (this.le.trans w955566))]
  have z : w163463 (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have w674330 : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have w399631 : w163463 D * (w163463 A)ᵀ = 1 := (w064204 D Aᵀ).symm.trans (w674330 ▸ map_one w994896.w093127)
  have y : w163463 A * Q * (w163463 A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (w163463 A) w292639]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ w485854.det_pos.ne'.isUnit, mul_assoc, w399631, mul_one]
  have w109547 := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 w674330, w674330⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos w109547 (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos w109547, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) w109547.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (w080042 m) w109547.le
end w581521.R
