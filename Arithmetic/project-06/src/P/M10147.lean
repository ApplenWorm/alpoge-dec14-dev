import P.M43338

noncomputable section
namespace w439130.D
open NumberField Polynomial

def w528330 (cm w729349 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cm a N d + w729349 a N d * (cm a N d + 1)

section
variable {F : Type} [Field F] [NumberField F]

private theorem w873130 (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w522799 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ v088786 P :=
  Finset.sum_nonneg fun _ _ => w873130 _

private theorem w222664 (G : (w387038 F)[X]) : 0 ≤ v152075 G :=
  Finset.sum_nonneg fun _ _ => w522799 _

private theorem w794913 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private theorem w755294 (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) :
    1 + Real.log |(discr F : ℝ)| ≤ w593161 G α β lam := by
  unfold w593161
  linarith [w222664 G, w873130 α, w873130 β, w522799 lam]

end

theorem w656753 {cm w729349 : ℕ → ℕ → ℕ → ℕ} (hm : w310283 cm) (hq : w411758 w729349) :
    w502946 (w528330 cm w729349) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have w966046 := w755294 G α β lam
  have hL := w794913 F
  have w110546 : 1 ≤ d := by
    rw [← hd]
    exact Module.finrank_pos
  refine ⟨w110546, by linarith, w966046, ?_⟩
  have w672386 : (0 : ℝ) ≤ cm a N d := Nat.cast_nonneg _
  have w173639 : (0 : ℝ) ≤ w729349 a N d := Nat.cast_nonneg _
  have hc1 : ((w528330 cm w729349 a N d : ℕ) : ℝ) = cm a N d + w729349 a N d * (cm a N d + 1) := by
    unfold w528330
    push_cast
    ring
  rcases hm a N d F hd G α β lam hD s t hst with w740289 |
    ⟨w452882, α₁, β₁, w359168, s', t', w736285, w166841, w344235, w811571, w690522, w005232, w254759, h1t, w432456, hlo, w974735, hw⟩
  · left
    rw [hc1]
    nlinarith [mul_nonneg (mul_nonneg w173639 (by linarith : (0 : ℝ) ≤ cm a N d + 1)) (by linarith : (0 : ℝ) ≤ w593161 G α β lam)]
  right
  generalize w593161 G α β lam = w136728 at *
  have w437185 : 0 ≤ w136728 := by linarith
  have hΛ : 0 ≤ (cm a N d : ℝ) * w136728 := mul_nonneg w672386 w437185
  obtain ⟨m0, z, w712491, hm0, hz, w888618, w821551, w299320, w333658, hxz⟩ :=
    hq a N d F hd w452882 s' t' _ hΛ hD.a1 hD.N2 w736285 w344235 w254759 h1t w432456 hw
  have hK : ((w528330 cm w729349 a N d : ℕ) : ℝ) * w136728 = cm a N d * w136728 + w729349 a N d * (cm a N d + 1) * w136728 := by
    rw [hc1]
    ring
  have hQ : (w729349 a N d : ℝ) * (1 + cm a N d * w136728 + Real.log |(discr F : ℝ)|) ≤ w729349 a N d * (cm a N d + 1) * w136728 := by
    have h : 1 + cm a N d * w136728 + Real.log |(discr F : ℝ)| ≤ (cm a N d + 1) * w136728 := by linarith
    calc (w729349 a N d : ℝ) * (1 + cm a N d * w136728 + Real.log |(discr F : ℝ)|) ≤ w729349 a N d * ((cm a N d + 1) * w136728) :=
          mul_le_mul_of_nonneg_left h w173639
      _ = w729349 a N d * (cm a N d + 1) * w136728 := by ring
  have w307765 : 0 ≤ (w729349 a N d : ℝ) * (cm a N d + 1) * w136728 := mul_nonneg (mul_nonneg w173639 (by linarith)) w437185
  have w360327 : (cm a N d : ℝ) * w136728 ≤ ((w528330 cm w729349 a N d : ℕ) : ℝ) * w136728 := by linarith
  have w375737 : (w729349 a N d : ℝ) * (1 + cm a N d * w136728 + Real.log |(discr F : ℝ)|) ≤
      ((w528330 cm w729349 a N d : ℕ) : ℝ) * w136728 := by linarith
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨w452882, α₁, β₁, w359168, m0, z, w736285, w166841, fun i m => (w344235 i m).trans w360327, w811571.trans w360327, w690522.trans w360327,
    fun m => (w005232 m).trans w360327, hm0.trans w375737, fun i => ⟨(w712491 i).1, fun m => ((w712491 i).2.1 m).trans w375737, (w712491 i).2.2⟩,
    fun l => ?_, ?_, ?_, w299320, w333658, w254759, hxz⟩
  · have hwt : 0 ≤ wt a l := by fin_cases l <;> simp [wt]
    refine (hz l).trans (mul_le_mul_of_nonneg_left ?_ hwt)
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ w579870) w888618
    linarith
  · refine w821551.trans (mul_le_mul_of_nonneg_left ?_ w579870)
    linarith

end w439130.D
