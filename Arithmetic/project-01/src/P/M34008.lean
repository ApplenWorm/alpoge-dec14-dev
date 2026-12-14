import P.M61363
import P.M26272
import P.M86535
import P.M43928
import P.M48971
import P.M72214
import P.M66830

open Metric Set Complex Real
open scoped Matrix ComplexOrder

namespace w439130.w772194

theorem w601942 : w813177 := by
  intro k H hH hpos
  obtain ⟨r, R, hr, hR, G, hG, hGH⟩ :=
    w438592.w813177.w925526.w192024 hH
  have w914767 : ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (G z)).PosDef := fun z hz => by
    rw [hGH hz]; exact hpos z hz
  obtain ⟨c, hc, R', hR', w563467, q, w190203, hq, hcon⟩ :=
    w438592.w813177.w560395.w606717 hr hR hG.continuousOn w914767
  set ρ : ℝ := (1 + R') / 2 with hρ
  have w519035 : 1 < ρ := by rw [hρ]; linarith
  have w227923 : ρ < R' := by rw [hρ]; linarith
  have w887066 : ρ < R := lt_of_lt_of_le w227923 w563467
  have w838571 : ContinuousOn G (sphere 0 ρ) := hG.continuousOn.mono fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; linarith, by rw [hz]; exact w887066⟩
  have w498342 : ∀ z ∈ sphere (0 : ℂ) ρ, ∀ ξ : Fin k → ℂ,
      ∑ i, ‖ξ i - ∑ j, (c : ℂ) * G z i j * ξ j‖ ^ 2 ≤ q ^ 2 * ∑ i, ‖ξ i‖ ^ 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact hcon z (by rw [hz]; linarith) (by rw [hz]; exact w227923)
  have hcol : ∀ j : Fin k, ∃ R₁ : ℝ, 1 < R₁ ∧ ∃ v : ℂ → Fin k → ℂ, DifferentiableOn ℂ v (ball 0 R₁) ∧
      ∀ m : ℕ, (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) = 0 := by
    intro j
    choose a ha using fun N => w438592.w813177.w661558.w767765 (by linarith) w190203 hq w838571 w498342 (Pi.single j 1) N
    exact w438592.w813177.w980344.v607141 hr w519035 w887066 hG _ a (fun N => (ha N).1) (fun N => (ha N).2)
  choose w007812 w797648 v w573381 hvc using hcol
  obtain ⟨R₁, hR₁, w755758⟩ : ∃ R₁ : ℝ, 1 < R₁ ∧ ∀ j, R₁ ≤ w007812 j := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨2, by norm_num, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, -, w095346⟩ := Finset.exists_min_image Finset.univ w007812 Finset.univ_nonempty
      exact ⟨w007812 j₀, w797648 j₀, fun j => w095346 j (Finset.mem_univ j)⟩
  set V : ℂ → Fin k → Fin k → ℂ := fun z i j => v j z i with w885043
  have w165578 : DifferentiableOn ℂ V (ball 0 R₁) := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact differentiableOn_pi.1 ((w573381 j).mono (ball_subset_ball (w755758 j))) i
  set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < min R R₁} with hA
  have w467323 : A ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := fun z hz => ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have w030833 : A ⊆ ball 0 R₁ := fun z hz => by
    rw [mem_ball_zero_iff]; exact hz.2.trans_le (min_le_right _ _)
  set W : ℂ → Fin k → Fin k → ℂ := fun z i j =>
    (c : ℂ) * ∑ l, G z i l * V z l j - (1 : Matrix (Fin k) (Fin k) ℂ) i j with w591657
  have w040182 : DifferentiableOn ℂ W A := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    refine (DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun l _ => ?_) _).sub_const _
    exact (differentiableOn_pi.1 (differentiableOn_pi.1 (hG.mono w467323) i) l).mul
      (differentiableOn_pi.1 (differentiableOn_pi.1 (w165578.mono w030833) l) j)
  have hsA : sphere (0 : ℂ) 1 ⊆ A := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; exact hr, by rw [hz]; exact lt_min hR hR₁⟩
  have w713276 : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz
  have w462571 : ∀ n : ℕ, ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹) (sphere 0 1) := fun n =>
    ((continuous_pow _).continuousOn).inv₀ fun z hz => pow_ne_zero _ (w713276 z hz)
  have w603770 : ∀ n : ℕ, CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ • W z) 0 1 := fun n =>
    ((w462571 n).smul (w040182.continuousOn.mono hsA)).circleIntegrable zero_le_one
  have w292249 : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • W z) = 0 := by
    intro n
    ext i j
    have w522744 := congrFun (hvc j n) i
    have hL : ∀ (F : ℂ → Fin k → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i j = ∮ z in C(0, 1), F z i j := by
      intro F hF
      have := ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Fin k → ℂ) i)).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have w980278 : ∀ (F : ℂ → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i = ∮ z in C(0, 1), F z i := by
      intro F hF
      have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have hci : CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v j z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) 0 1 := by
      refine ((w462571 n).smul ?_).circleIntegrable zero_le_one
      have w127074 : sphere (0 : ℂ) 1 ⊆ ball 0 (w007812 j) := fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; exact w797648 j
      refine continuousOn_pi.2 fun i' => ?_
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)).sub continuousOn_const
      exact (continuousOn_pi.1 (continuousOn_pi.1 (hG.continuousOn.mono (hsA.trans w467323)) i') l).mul
        (continuousOn_pi.1 ((w573381 j).continuousOn.mono w127074) l)
    rw [hL _ (w603770 n), Pi.zero_apply, Pi.zero_apply]
    rw [w980278 _ hci, Pi.zero_apply] at w522744
    rw [← w522744]
    congr 1
    funext z
    simp only [w591657, w885043, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply]
  obtain ⟨R₂, hR₂, Y, hY, w597482, hWY⟩ :=
    w438592.w813177.w763546.w349951 (W := W) hr (lt_min hR hR₁) w040182 w292249
  refine w438592.w813177.w260262.w562322 (lt_min hR₁ hR₂) hc hpos
    (w165578.mono (ball_subset_ball (min_le_left _ _))) (hY.mono (ball_subset_ball (min_le_right _ _)))
    w597482 fun z hz => ?_
  ext i j
  have h2 := congrFun (congrFun (hWY z hz) i) j
  simp only [Matrix.of_apply] at h2
  rw [Matrix.add_apply, ← h2]
  simp [w591657, Matrix.mul_apply, hGH hz, Finset.mul_sum, mul_comm, mul_left_comm]

end w439130.w772194
