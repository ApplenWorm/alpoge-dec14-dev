import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

theorem w656143 : w846557 := by
  intro w869096 w501723 w389050 w766406 w506021 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.w837146
  have w275207 := hK.w209095
  have w627932 : 0 ≤ K.S.v159054 := Real.sqrt_nonneg _
  have w177318 := hK.w326564
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.w189020 (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.v523752 59
    push_cast at h₁
    linarith
  have w080981 : (c : ℝ) * K.μ + c' * K.μ + K.S.w456622 < K.S.card := by
    refine hK.w259079 ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.w456622 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have w750881 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.w118401]) (by norm_num))
  have w800715 := (w506021 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') w750881)
  have w130709 := (w506021 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) w750881)
  have hπ := hK.w987722.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.w765278 Z w d x f j m →
      K.S.w710721 Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (w869096 K.S).mono hx.2 le_rfl fun P hP hR => (w389050 K.S P Z w d x f _ hP hR).w305471 x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := w766406 K.S Z w a b y y' e e' _ _ _ hF w800715 w130709 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') w080981
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (w501723 K.S a b).2.2⟩

end w439130.w906888.w682013.v992012
