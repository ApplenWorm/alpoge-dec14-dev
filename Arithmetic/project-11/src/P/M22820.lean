import P.M54950
import P.M25209

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466

private theorem v210071 {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem w008717 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (w213991 α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (w213991 α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y) ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [w224828, one, one_smul, w213991]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y) (α.toNNReal • x) :=
        w933315 _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, w903466.v039638, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j : ℕ} {t l η : ℝ} (T : v298554 W n l η) (hj : j < n)
  {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
include hj hE

private theorem w490309 (hl : 0 ≤ lo η l) (σ : ℤ) :
    w225675 (v532100 T j E₁ E₂ σ) = w771743 η l j ∧ (v532100 T j E₁ E₂ σ).v463997 = 0 := by
  have hL := v645675.w926828 hE σ
  have h₂ := (w250976.1 hE).2.1
  have sq := w502244.w821170 (T.w907751 (j + 1) hj) (T.w907751 j hj.le).eqv hE σ
  rw [(T.w804817 (j + 1) hj E₁ (w250976.1 hE).1).1, (T.w804817 j hj.le E₂ h₂).1] at sq
  have hsq : w225675 (T.G (j + 1) (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * v489123 η) := by
    rw [show (2 * j + 1) * v489123 η = ((j + 1 : ℕ) : ℝ) * v489123 η + j * v489123 η by push_cast; ring, ← sq,
      Real.sqrt_sq (w603083 _)]
  have w833458 : v532100 T j E₁ E₂ σ = w170394 η l • (T.G (j + 1) (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [v532100, v645675.w501155, v645675.w917709]
  refine ⟨by rw [w833458, w889675, w170394, Real.coe_toNNReal _ hl, hsq, w771743], ?_⟩
  rw [w833458, w560912.w064075, w560912.w115079, w842465 ((T.w907751 (j + 1) hj).w252960 _ hL),
    w842465 ((T.w907751 j hj.le).w252960 _ h₂), add_zero, mul_zero]

private theorem v220501 (w654594 : w111917 p n t η l) : w593731 W t η l (w771743 η l j) (v532100 T j E₁ E₂) := by
  have hw := v645675.w247121 w654594.par.w512593 w654594.par.w173977 (by linarith [w654594.par.w079641])
  have w281919 : 0 < lo η l := by linarith [hw.w406919, w654594.par.w079641]
  have t1 : 1 ≤ t := by linarith [w654594.w641148]
  have w166225 : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [w654594.pow, w654594.w641148]
  have w303567 : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := w166225.trans (Nat.le_ceil l)
    exact_mod_cast this
  have w374330 : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [w654594.par.lp, w654594.par.w079641])
  have w450000 : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨w681495, w437339⟩ := w490309 T hj hE w281919.le σ
  refine ⟨w681495, w437339, fun g hg => ?_⟩
  have hα : 2 * Real.exp (v489123 η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one w450000]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast w303567
    linarith [hw.w419725, hw.small]
  obtain ⟨norm, w305471⟩ := T.w903478 j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ w303567
    (v210071 (ZMod p) w374330) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * w225675 (v532100 T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - w225675 g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (v579514 η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * w170394 η l)⁻¹ • g)
      (T.w950745 j (1 - 1 / ⌈l⌉₊) (v642264 E₁ E₂ σ) ⊞₂ T.w950745 j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * v489123 η) / ⌈l⌉₊ := by
    subst hg
    exact w305471
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(w490309 T hj hE w281919.le _).1] at this
    rw [w469999]
    linarith
  have hL := v645675.w926828 hE σ
  have w463963 := (w250976.1 hE).2.1
  have w786746 : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one w450000).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have w642916 : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [w786746.2], by linarith [w786746.1]⟩
  have d₁ : dist (T.w950745 j (1 - 1 / ⌈l⌉₊) (v642264 E₁ E₂ σ)) (T.w950745 j 1 (v642264 E₁ E₂ σ)) = 1 / ⌈l⌉₊ * √(v489123 η) := by
    rw [v645675.w917709, v645675.w533953 T hj w642916 hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(v489123 η) := by
    have := v645675.w533953 T hj (α := 0) ⟨le_rfl, zero_le_one⟩ w463963
    rwa [show T.w950745 j 0 E₂ = T.G j E₂ by simp [v298554.w950745, w213991], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.w950745 j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(v489123 η) :=
    (w008717 w786746 _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * w170394 η l with hc
  have w698356 : (c : ℝ) = ⌈l⌉₊ * lo η l := by rw [hc, NNReal.coe_mul, w170394, Real.coe_toNNReal _ w281919.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [w698356, NNReal.coe_zero] at this
    exact (mul_pos w450000 w281919).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • v532100 T j E₁ E₂ σ = c • (T.w950745 j 1 (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [v532100, v645675.w501155, smul_smul]
  have w278090 : dist (c⁻¹ • g) (T.w950745 j 1 (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * v489123 η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(v489123 η) + 1 / ⌈l⌉₊ * √(v489123 η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((w933315 _ _ _ _).trans (add_le_add d₁.le d₂)))
  have w169351 : √(v489123 η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← w654594.width]
    exact Real.sqrt_le_sqrt hw.w433810
  have w120777 : 0 ≤ √(v489123 η) := Real.sqrt_nonneg _
  have r2 : √(2 * v489123 η) = √2 * √(v489123 η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • v532100 T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.w950745 j 1 (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.w950745 j 1 (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂) := w903466.v039638 _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * v489123 η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(v489123 η) + 1 / ⌈l⌉₊ * √(v489123 η))) := by
        rw [← w698356]
        exact mul_le_mul_of_nonneg_left w278090 c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(v489123 η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) w120777)
          (by linarith [w654594.par.w079641])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem v094498 : w850933 := by
  intro p _ _ w103826 n j t η l S E₁ E₂ w654594 hj hE
  have w002935 := v220501 S.T hj hE w654594
  refine ⟨w002935, fun σ => ?_⟩
  obtain ⟨w681495, w437339, w482450⟩ := w002935 σ
  refine ⟨by rw [(S.w839020 _).2, w681495], by rw [(S.w839020 _).1, w437339], fun g hg => ?_⟩
  have w374330 : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [w654594.par.lp, w654594.par.w079641])
  obtain ⟨w641148, w305471⟩ := w482450 _ rfl
  rw [hg, ← S.w233226 (v210071 _ w374330), (S.w839020 _).2, ← S.w460046, S.w739804]
  exact ⟨w641148, w305471⟩

end w439130.E.w969710
