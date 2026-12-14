import P.M94991
import P.M89270
import P.M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open w810138 (w300491 v460876 w143928)
theorem w922866 : w698331 := by
  intro hS hD η hη D₀ y₀ t₀ w469651 n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ w469651 n
  obtain ⟨w930378, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (w930378 + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t w458073 hn hBC w169809 Γ Y B w086161 k k₀ κ f u₀ hk₀ hB hT w649543 w407711 w427139
  have w557112 : |(w825663 D.L ℤ).det| ≤ (X : ℤ) := by unfold w748115 at hBC; exact hBC.2.2.2.2.1
  have w058356 := hD' D X hn w458073 w557112
  have hSc := hS' D ι X t w458073 hn hBC w169809 Γ Y B w086161
  have w970366 : cS + 1 ≤ (2 * cS + 10) * (w930378 + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have w532320 : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have w982931 : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have w554030 : ∀ (K κ' : ℕ) (C : ℝ) (w : w295602 D.n ℝ → ℂ), 0 < K → 1 ≤ C → w380327 D Γ 1 K w →
      (∀ y ∈ D.X, w225675 D K w y ≤ C) → ∀ y ∈ D.X, ¬ w739545 D ((X + Y + 1 + K + κ' + 2) ^ w930378) y →
        w225675 D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy w125360
    have w819175 : 0 < C := by linarith
    have w929843 : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg w819175.le]
    have hb : ∀ y ∈ w409063 D (w093127 1), w225675 D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [w499866, w929843]
      exact (inv_mul_le_iff₀ w819175).mpr (by linarith [hwb y (w372331.mp hy)])
    have := w058356 Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) w086161 (w478177 D) (mul_one _) w218927 hK0
      (w132465 hw _) hb y (w372331.mpr hy) w125360
    rw [w499866, w929843] at this
    exact (inv_mul_le_iff₀ w819175).mp this
  have w893120 : ∀ y, ¬ w739545 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y →
      ¬ w739545 D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y := by
    intro y h h'
    exact h (w299064 (Nat.pow_le_pow_left (by omega) _) h')
  have w457640 : ∀ i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), w225675 D k (f i l) y ≤ 1 := by
    unfold w334057 v783589 at w649543; exact w649543
  have w977443 : ∀ i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [w387677]
    have a := w427139 y (w125043 hy)
    have b := w457640 i l hl y hy
    have c0 := w801086 D k₀ u₀ y
    have c1 := w801086 D k (f i l) y
    nlinarith
  have w044020 : ∀ i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l),
      ¬ w739545 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y →
        w225675 D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy w125360
    rw [w387677]
    have a := w554030 k₀ (2 * κ + 2 * cS + 3) 1 u₀ w532320 le_rfl w407711 w427139 y (w125043 hy) (w893120 y w125360)
    have b := w457640 i l hl y hy
    have c1 := w801086 D k (f i l) y
    rw [one_mul] at a
    calc w225675 D k₀ u₀ y * w225675 D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have w137398 : w457959 D (w039537 ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    w920373 (w504318 hT (Nat.pow_le_pow_right hsB (by omega))) w407711
  have w182151 : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378 + 2) ^ cS ≤ B :=
    le_trans (w964260 (X + Y) k k₀ κ cS w930378) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  try have w602661 := w399838.w930260.w588642.eq hE
  have w465394 : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact w526363 cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, w380327 D Γ 1 (k₀ + k) v ∧
      (∀ i l, w925012 D B (t i) l → ∀ y ∈ w409063 D (w093127 l), w225675 D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ w739545 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y →
        w225675 D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, w263818, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact w977443 i l hl y hy
      · rw [w558856]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, w573381, hv1, w291978⟩ := ih (by omega)
      have w112154 := w119955 w137398 w573381 ((2 : ℂ) ^ j)
      have w998525 : w334057 D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold w334057 v783589
        intro i l hl y hy
        rw [w499866, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * w225675 D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, w108786, hu2⟩ := hSc (k₀ + k) _ _ w982931 w182151 w112154 w998525
      unfold v783589 at hu2
      have w625383 : ∀ y ∈ D.X, ¬ w739545 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y →
          w225675 D (k₀ + k) u y ≤ E := by
        intro y hy w125360
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact w554030 (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [w108786 y hy]) y hy w125360
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, w239409 w573381 (w132465 hu _), fun i l hl y hy => ?_,
        fun y hy w125360 => ?_⟩
      · by_cases w125360 : w739545 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ w930378) y
        · have h2 : w225675 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy w125360
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : w225675 D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * w225675 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold w225675; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := w044020 i l hl y hy w125360
          have b := w291978 y (w125043 hy) w125360
          have c := w625383 y (w125043 hy) w125360
          have s1 := w420045 D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := w318152 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [w499866, hn2] at s2
          have w462571 : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have w087246 : (2⁻¹ : ℝ) ^ j * w225675 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have w105579 : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 w465394
          nlinarith
      · have b := w291978 y hy w125360
        have c := w625383 y hy w125360
        have s2 := w318152 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [w499866, hn2] at s2
        have w087246 : (2⁻¹ : ℝ) ^ j * w225675 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, w573381, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, w573381, ?_⟩
  unfold w334057 v783589
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (w553685 κ)
end w581521.w569026
