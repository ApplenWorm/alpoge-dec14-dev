import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

theorem w656143 : w846557 := by
  intro w763812 w506021 A d n K hK σ _ _ Z a b y y' e e' i i' c c' hF hy hy' hi hi' hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w171548, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w542852, hNM, -, -, w140992, -, -⟩ :=
    w763812.rep
  have hL := w506021 K hK
  have hπ := hK.w987722.1
  have hμ := hK.w837146
  have w275207 := hK.w456622.2.1
  have w170274 := hK.w456622.1
  have w215843 : 0 ≤ (c : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c) hμ
  have w157013 : 0 ≤ (c' : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c') hμ
  have w627932 : 0 ≤ K.S.v159054 := Real.sqrt_nonneg _
  have w177318 := hK.w326564
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.w189020 (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.v523752 59
    push_cast at h₁
    linarith
  have w080981 : (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.w456622 < K.S.W.card := by
    refine hK.w259079 ?_
    calc (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.w456622 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have w609235 : (c : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ w080981
    linarith
  have w432224 : (c' : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ w080981
    linarith
  have w146387 : 1 ≤ K.Q := le_trans (by norm_num) hK.w118401
  have w755268 : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right c c') (hc.trans (pow_le_pow_right₀ w146387 (by norm_num)))
  have w696954 : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left c' c) (hc.trans (pow_le_pow_right₀ w146387 (by norm_num)))
  have w800715 := hL.low c y hy.1 w755268
  have w130709 := hL.low c' y' hy'.1 w696954
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ (j : ℝ) * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have r : w710721 K.S Z a y e (10 * K.π) (c * K.μ) :=
    w171548 K.S Z (fun P E => K.S.ζ P E a) y e _ _ e _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : w710721 K.S Z b y' e' (10 * K.π) (c' * K.μ) :=
    w171548 K.S Z (fun P E => K.S.ζ P E b) y' e' _ _ e' _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := w542852 K.S Z a b y y' e e' _ _ _ _ r r' w800715 w130709 hF w080981
  have hN := hNM K.S Z a y e _ _ _ r hF w609235
  have hN' := hNM K.S Z b y' e' _ _ _ r' hF w432224
  have hI := w140992 K.S Z a b y y' e e' _ _ _ _ r r' w800715 w130709 hF w080981
  have w681963 : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : w225675 y ≤ w113447 K.S a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans (by linarith), ?_, hN.2.1, hN.2.2, ?_⟩
  · refine hI.trans ?_
    have h₁ : e' * w225675 y ≤ e' * (w113447 K.S a 0 + e) := mul_le_mul_of_nonneg_left hny w681963
    have h₂ : K.S.v159054 ^ 2 / 2 ≤ 1 := by nlinarith
    nlinarith
  · simp [w113447, w915440]

end w439130.E.w816080
