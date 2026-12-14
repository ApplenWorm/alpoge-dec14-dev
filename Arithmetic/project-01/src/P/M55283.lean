import P.M10298
import P.M55267
import P.M98016
import P.M49435
set_option autoImplicit false

open Module
theorem w249175.P.w236595 (he : w249175.v931748) (hk : w249175.w678707) : w249175.w025537 := by
  intro F r D A fd hD h0 hA
  have : NumberField F := ⟨⟩
  choose y hy c c0 hc using hA
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin r) (Fin r) F, ∀ i, y i = algebraMap F w249175.Q ∘ B i := ⟨fun i j => ⟨y i j, hy i j⟩, fun _ => rfl⟩
  have e : A = Matrix.diagonal c * B.map (algebraMap F w249175.Q) := by
    ext i j
    rw [Matrix.diagonal_mul, hc i, hB i]
    rfl
  have w277002 : B.det ≠ 0 := fun z => h0 (by
    rw [e, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, mul_zero])
  have d : ∀ v, w249175.w673381 v A = w249175.P.w622014.w309973 v (B.map (algebraMap F w249175.Q)) := fun v => by
    rw [← w249175.P.w622014.w369515 v (e ▸ h0), ← e]
    rfl
  have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have l : ∑ i, Height.logHeight (B i) + finrank ℚ F * (r * Real.log r) ≤ D * (∑ i, w249175.ht (A i) + r * Real.log r) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (add_nonneg
      (Finset.sum_nonneg fun i _ => (hk _ _ (A i) (A i)).1) (mul_nonneg r.cast_nonneg (Real.log_natCast_nonneg r))))
    rw [mul_add, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(hk _ _ (A i) (A i)).2.1 (y i) ⟨c i, c0 i, hc i⟩, hB i, he (Fin r) F _ (B i), mul_div_cancel₀ _ n0.ne']
  have k := w249175.P.w622014.w236595 (algebraMap F w249175.Q) (fun _ n _ h => w249175.P.w793557.w265827 n h) (fun _ _ h => w955610.w074820 h) w277002
  simp only [d]
  exact ⟨fun P v w573381 => (k.1 P v w573381).trans l, fun φ v w573381 => (k.2 φ v w573381).trans l⟩
