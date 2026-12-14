import P.M40062
import P.M90761

namespace w439130.w906888
open NumberField Polynomial w357961 w439130.D v896959

theorem w856141 : w906770 := by
  intro F _ _ m n A l hl hA
  classical
  set B := A.map (algebraMap (𝓞 F) F) with hB
  obtain ⟨a, c, ha, w557112⟩ := w439130.D.v653925.w120458 B
  set δ : 𝓞 F := (A.submatrix a c).det with hδ
  have w789391 : ((δ : 𝓞 F) : F) = (B.submatrix a c).det := RingHom.map_det _ _
  have w522544 : δ ≠ 0 := by
    intro h0
    apply w557112
    rw [← w789391, h0]
    rfl
  refine ⟨δ, w522544, ?_, ?_⟩
  ·
    have hk : B.rank ≤ m := by
      simpa using Fintype.card_le_of_injective a ha
    set Y : ℝ := ((m + n + 1 : ℕ) : ℝ) * Real.exp l with hY
    have w722820 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 (m + n))
      (Real.one_le_exp hl)
    have w023342 : ∀ i j, house (((A.submatrix a c) i j : 𝓞 F) : F) ≤ Real.exp l := by
      intro i j
      have h1 := Real.exp_le_exp.2 (hA (a i) (c j))
      rw [w168457, Real.exp_log (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    have hfac : ((B.rank.factorial : ℕ) : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank := by
      exact_mod_cast (Nat.factorial_le_pow B.rank).trans (Nat.pow_le_pow_left (by omega) _)
    have hh : house ((δ : 𝓞 F) : F) ≤ Y ^ (m + n) := by
      calc house ((δ : 𝓞 F) : F)
            ≤ (Fintype.card (Fin B.rank)).factorial * Real.exp l ^ Fintype.card (Fin B.rank) :=
            w344355 _ _ (Real.exp_pos l).le w023342
        _ = (B.rank.factorial : ℝ) * Real.exp l ^ B.rank := by rw [Fintype.card_fin]
        _ ≤ ((m + n + 1 : ℕ) : ℝ) ^ B.rank * Real.exp l ^ B.rank :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = Y ^ B.rank := by rw [hY, mul_pow]
        _ ≤ Y ^ (m + n) := pow_le_pow_right₀ w722820 (by omega)
    calc w168457 δ ≤ Real.log (Y ^ (m + n)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ w722820) hh)
      _ = (m + n) * (l + Real.log (m + n + 1)) := by
          rw [Real.log_pow, hY, Real.log_mul (by positivity) (Real.exp_pos l).ne', Real.log_exp]
          push_cast
          ring
  ·
    intro K _ φ w792448
    have w401108 : ((A.map φ).submatrix a c).det ≠ 0 := by
      have : (A.map φ).submatrix a c = φ.mapMatrix (A.submatrix a c) := rfl
      rw [this, ← RingHom.map_det]
      exact w792448
    calc B.rank = Fintype.card (Fin B.rank) := (Fintype.card_fin _).symm
      _ ≤ (A.map φ).rank := w439130.D.v653925.w243986 _ a c w401108

end w439130.w906888
