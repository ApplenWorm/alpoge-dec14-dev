import P.M10432
import P.M99357
set_option autoImplicit false

noncomputable section
namespace w581521.R
open Matrix w581521.L
open w810138 (w163463 w654877)
open scoped Kronecker
variable {n : ℕ} {L : w148367 n} {y z : w295602 n ℝ}

theorem w270905 (w407511 : w810138.w672972) : w112019 := fun D P c hc => by
  obtain ⟨C, H⟩ := w537118 w407511 (Fin D.n) hc
  refine ⟨∑ i, ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|, fun U y N ⟨hy, χ, w⟩ o d => ?_⟩
  choose b w747348 w583709 using fun i => d.2 (Pi.single i 1)
  let v : w427199 D.n ℤ := (of b)ᵀ
  have e1 : ∀ a, w684624 (v *ᵥ a) = ∑ i, (a i : ℚ) • w684624 (b i) := fun a => by ext; simp [v, w684624, mulVec, dotProduct, mul_comm]
  have e2 : ∀ a : w295602 D.n ℤ, w684624 a = ∑ i, (a i : ℚ) • w684624 (Pi.single i 1) := fun a => by ext; simp [w684624, Pi.single_apply]
  have r1 : ∀ x, w163463 v *ᵥ x ∈ w398963 U := fun x => by
    rw [show w163463 v *ᵥ x = ∑ i, x i • w729349 (w684624 (b i)) by ext; simp [v, w729349, w684624, w163463, mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v286093.w990276 (w747348 i))
  have r2 : ∀ x ∈ w398963 U, (((N : ℝ) • 1 - w163463 v)ᵀ * w825663 D.L ℝ) *ᵥ x = 0 := fun x hx =>
    v286093.w211200 (mulVecLin _) ⊥ (fun a ha => funext fun i => by
      have := v286093.w330584 ((N : ℚ) • w684624 (Pi.single i 1) - w684624 (b i)) a
      rw [w583709 i a ha, Rat.cast_zero] at this
      rw [mulVecLin_apply, ← mulVec_mulVec]
      refine Eq.trans (congrArg (· ⬝ᵥ _) (funext fun k => ?_)) this
      by_cases h : k = i <;> simp [v, w729349, w684624, w163463, h]) hx
  have w080042 : ((N : ℝ) • 1 - w163463 v)ᵀ * D.w569409 y * w163463 v = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := r2 _ (v286093.w443828 o (r1 (Pi.single i 1)))
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc _ (w825663 D.L ℝ)] at this
    rw [zero_mulVec, show D.w569409 y = -(w825663 D.L ℝ * w178655 D.L y) from rfl, mul_neg, neg_mul, neg_mulVec, this, neg_zero]
  have w314287 : (0 : ℝ) < N := Nat.cast_pos.2 d.1
  have w419095 : (D.w569409 y)ᵀ = D.w569409 y := (v286093.w716345 hy).1
  have u := (v286093.w716345 hy).det_pos.ne'
  rw [transpose_sub, transpose_smul, transpose_one, sub_mul, sub_mul, sub_eq_zero, smul_mul_assoc, one_mul,
    smul_mul_assoc] at w080042
  have s : (w163463 v)ᵀ * D.w569409 y = D.w569409 y * w163463 v := smul_right_injective _ w314287.ne' (by
    have := congrArg transpose w080042
    simp only [transpose_smul, transpose_mul, w419095, transpose_transpose, ← mul_assoc] at this
    exact this.trans w080042.symm)
  have q : w163463 v * w163463 v = (N : ℝ) • w163463 v := by
    rw [← nonsing_inv_mul_cancel_left _ (w163463 v * w163463 v) u.isUnit, ← mul_assoc (D.w569409 y), ← s, ← w080042, mul_smul_comm,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  obtain ⟨k, w456038, w475049⟩ := w075301 (e := (N : ℝ)⁻¹ • w163463 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ w314287.ne'])
  have B := H _ v P.1 P⁻¹.1 χ ((D.n + 1) * N ^ 2) P.mul_inv w u s (by positivity) (by
    rw [trace_smul, inv_smul_eq_iff₀ w314287.ne'] at w475049
    have : (k : ℝ) ≤ D.n := by exact_mod_cast w456038.trans_eq (Fintype.card_fin _)
    rw [q, trace_smul, w475049, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos w314287 w314287])
  refine ⟨v, fun i j => ?_, fun a => ⟨e1 a ▸ U.sum_mem fun i _ => U.smul_mem _ (w747348 i), fun x hx => ?_⟩⟩
  · have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
      simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    generalize P⁻¹.1 * v * P.1 = v' at B e
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|)
        (fun _ _ => by positivity) (Finset.mem_univ i))) (sq_nonneg _))
    simp only [e, mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul, abs_mul, mul_right_comm _ _ ((N : ℝ) ^ 2), mul_assoc _ _ ((N : ℝ) ^ 2), mul_assoc |C|]
    gcongr
    exact (B k l).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · rw [e1, e2 a, Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, w583709 i x hx, smul_zero]

end w581521.R
