import P.M61363

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff

namespace w439130.w772194

private lemma w103877 {N k : ℕ} (B : Fin k → v506607 N)
    (hB : LinearIndependent ℂ B) :
    ∃ Λ : v506607 N →L[ℂ] (Fin k → ℂ), ∀ j, Λ (B j) = Pi.single j 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ B)
    (LinearMap.ker_eq_bot.mpr hB.fintypeLinearCombination_injective)
  refine ⟨LinearMap.toContinuousLinearMap g, fun j => ?_⟩
  have h := congrArg (fun h => h (Pi.single j (1 : ℂ))) hg
  simpa using h

private lemma w525163 {n : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f g : v506607 n →L[ℂ] M} (h : ∀ j, f (w984732 j) = g (w984732 j)) : f = g := by
  apply ContinuousLinearMap.coe_injective
  refine (Pi.basisFun ℂ (Fin n)).ext fun j => ?_
  simpa [w984732] using h j

private lemma w781915 {N : ℕ} (ℓ : v506607 N →L[ℂ] ℂ) (k : v506607 N → ℝ)
    (y₀ : v506607 N) (r : ℝ) (hk : ContDiff ℝ ∞ k) (hr : r < ‖y₀‖)
    (w579418 : ∀ z, r < dist z y₀ → k z = 0) :
    v935088 fun y => k ((ℓ y)⁻¹ • y) := by
  refine ⟨?_, fun c y hc => ?_⟩
  · intro y hy
    have hy0 : y ≠ 0 := hy
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hℓ : ℓ y = 0
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have w286368 : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set R := ‖y₀‖ + r with hR
      have h1 : ∀ᶠ z in 𝓝 y, ‖y‖ / 2 < ‖z‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith)
      have h2 : ∀ᶠ z in 𝓝 y, ‖ℓ z‖ * R < ‖y‖ / 2 := by
        refine ((continuous_norm.comp ℓ.continuous).mul continuous_const).continuousAt.eventually_lt
          continuousAt_const ?_
        simp [hℓ, w286368]
      filter_upwards [h1, h2] with z w922698 hz2
      apply w579418
      by_cases hz : ℓ z = 0
      · simpa [hz, dist_eq_norm] using hr
      · have hpos : 0 < ‖ℓ z‖ := norm_pos_iff.mpr hz
        have w619423 : R < ‖(ℓ z)⁻¹ • z‖ := by
          rw [norm_smul, norm_inv, lt_inv_mul_iff₀ hpos]
          linarith
        have := norm_sub_norm_le ((ℓ z)⁻¹ • z) y₀
        rw [dist_eq_norm]
        linarith
    · have hp : ContDiffAt ℂ ∞ (fun y => (ℓ y)⁻¹ • y) y :=
        (ℓ.contDiff.contDiffAt.inv hℓ).smul contDiffAt_id
      exact hk.contDiffAt.comp y (hp.restrict_scalars ℝ)
  · refine congrArg k ?_
    by_cases hℓ : ℓ y = 0
    · simp [hℓ]
    · rw [map_smul, smul_eq_mul, smul_smul, mul_inv, mul_assoc, mul_comm (ℓ y)⁻¹ c, ← mul_assoc,
        inv_mul_cancel₀ hc, one_mul]

theorem w643677 : v651840 := by
  intro N n χ t₀ ψ hχ hB hψ
  obtain ⟨Λ, hΛ⟩ := w103877 _ hB
  set w997869 := fderiv ℂ χ t₀
  set y₀ := χ t₀ with hy₀
  let ℓ : v506607 N →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp Λ
  let L : v506607 N →L[ℂ] v506607 n :=
    ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj j.succ).comp Λ
  have w226755 : ℓ y₀ = 1 := by
    have := hΛ 0
    simp [w926074] at this
    simp [ℓ, y₀, this]
  have w885782 : L y₀ = 0 := by
    have := hΛ 0
    simp [w926074] at this
    ext j
    simp [L, y₀, this, Fin.succ_ne_zero]
  have w670494 : ℓ.comp w997869 = 0 := by
    refine w525163 fun j => ?_
    have := hΛ j.succ
    simp [w926074] at this
    simp [ℓ, w997869, this, (Fin.succ_ne_zero j).symm]
  have w114902 : L.comp w997869 = ContinuousLinearMap.id ℂ _ := by
    refine w525163 fun j => ?_
    have := hΛ j.succ
    simp [w926074, w984732] at this
    ext i
    simp [L, w997869, w984732, this, Pi.single_apply]
  have w376265 : HasFDerivAt χ w997869 t₀ := hχ.differentiableAt.hasFDerivAt
  set G : v506607 n → v506607 n := fun t => (ℓ (χ t))⁻¹ • L (χ t)
  have w568790 : ContDiffAt ℂ ω G t₀ := by
    have w298630 : ContDiffAt ℂ ω χ t₀ := hχ.contDiffAt
    exact ((ℓ.contDiff.contDiffAt.comp t₀ w298630).inv (by simpa [y₀] using w226755.symm ▸ one_ne_zero)).smul
      (L.contDiff.contDiffAt.comp t₀ w298630)
  have w779249 : HasFDerivAt G ((ContinuousLinearEquiv.refl ℂ (v506607 n) : v506607 n →L[ℂ] v506607 n)) t₀ := by
    have h1 : HasFDerivAt (fun t => ℓ (χ t)) (ℓ.comp w997869) t₀ := ℓ.hasFDerivAt.comp t₀ w376265
    have w860464 := (hasDerivAt_inv (show ℓ (χ t₀) ≠ 0 by simp [← hy₀, w226755])).hasFDerivAt.comp t₀ h1
    have h2 : HasFDerivAt (fun t => L (χ t)) (L.comp w997869) t₀ := L.hasFDerivAt.comp t₀ w376265
    refine (w860464.smul h2).congr_fderiv ?_
    rw [w670494, w114902]
    simp [← hy₀, w226755, w885782]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set H := w568790.localInverse w779249 hn
  have w069535 : ContDiffAt ℂ ω H (G t₀) := w568790.to_localInverse w779249 hn
  have hleft : ∀ᶠ t in 𝓝 t₀, H (G t) = t := (w568790.hasStrictFDerivAt' w779249 hn).eventually_left_inverse
  have w765712 : G t₀ = L y₀ := by simp [G, ← hy₀, w226755]
  have w048361 : H (G t₀) = t₀ := hleft.self_of_nhds
  have w387345 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ (fun z => ψ (H (L z))) z := by
    have w788170 : Tendsto L (𝓝 y₀) (𝓝 (G t₀)) := by
      rw [w765712]; exact L.continuous.tendsto y₀
    have w757326 : Tendsto H (𝓝 (G t₀)) (𝓝 t₀) := by
      simpa [w048361] using w069535.continuousAt.tendsto
    have e1 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℂ ω H (L z) := w788170.eventually (w069535.eventually (by simp))
    have e2 : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ ψ (H (L z)) := w788170.eventually (w757326.eventually hψ)
    filter_upwards [e1, e2] with z w922698 hz2
    exact hz2.comp z (((w922698.of_le le_top).restrict_scalars ℝ).comp z (L.contDiff.contDiffAt.restrict_scalars ℝ))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp w387345
  have w140112 : 0 < ‖y₀‖ := norm_pos_iff.mpr fun h => by simp [h] at w226755
  set ρ := min (r₀ / 2) (‖y₀‖ / 2)
  have w083854 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρr : ρ ≤ r₀ / 2 := min_le_left _ _
  have w046161 : ρ ≤ ‖y₀‖ / 2 := min_le_right _ _
  let β : ContDiffBump y₀ := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  let k : v506607 N → ℝ := fun z => β z * ψ (H (L z))
  have w579418 : ∀ z, ρ < dist z y₀ → k z = 0 := fun z hz => by
    simp [k, β.zero_of_le_dist (x := z) (by exact hz.le)]
  have hk : ContDiff ℝ ∞ k := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : dist z y₀ < r₀
    · exact β.contDiff.contDiffAt.mul (hball z hz)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hlt : ρ < dist z y₀ := by linarith [not_lt.mp hz]
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_id.dist continuous_const).continuousAt hlt] with w hw
      exact w579418 w hw
  refine ⟨fun y => k ((ℓ y)⁻¹ • y), w781915 ℓ k y₀ ρ hk (by linarith) w579418, ?_⟩
  have w298630 := hχ.continuousAt
  have hpc : ContinuousAt (fun t => (ℓ (χ t))⁻¹ • χ t) t₀ :=
    ((ℓ.continuous.continuousAt.comp w298630).inv₀ (by simp [← hy₀, w226755])).smul w298630
  have w167635 : Tendsto (fun t => (ℓ (χ t))⁻¹ • χ t) (𝓝 t₀) (𝓝 y₀) := by
    simpa [← hy₀, w226755] using hpc.tendsto
  have w660186 : ∀ᶠ t in 𝓝 t₀, (ℓ (χ t))⁻¹ • χ t ∈ closedBall y₀ (ρ / 2) :=
    w167635.eventually (closedBall_mem_nhds y₀ (by linarith))
  filter_upwards [w660186, hleft] with t w038255 w342257
  have hL : L ((ℓ (χ t))⁻¹ • χ t) = G t := by simp [G]
  simp only [k]
  rw [β.one_of_mem_closedBall w038255, hL, w342257, one_mul]

end w439130.w772194
