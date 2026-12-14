import P.M28213

noncomputable section

open Set Filter Topology Metric

namespace w439130.w705092.w494574.w561867
open w823593

private lemma w534312 {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ δ > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → p s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun s hs hsδ => h (by rwa [dist_zero_right]) hs⟩

private lemma w540393 {N : ℕ} (hN : 0 < N) :
    Tendsto (fun r : ℝ => r ^ ((N : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hN' : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 ((N : ℝ)⁻¹) (Or.inr hN'.le)).tendsto
    rw [Real.zero_rpow hN'.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma v206538 (ρ : ℝ) (N : ℕ) (θ : ℝ) :
    circleMap 0 ρ θ ^ N = circleMap 0 (ρ ^ N) (0 + N * θ) := by
  simp only [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma w963720 {k d n : ℕ} (Q : w653334 k d n) (A : v298554 (w514595 k (d + 2) n))
    (Ω : Set (w514595 k (d + 2) n)) (v : Fin k) (hR : Q.w163708 A Ω v) (w335322 : w313086)
    (w570446 : w684022) (w876472 : w041997) (y : ℂ → w514595 k (d + 2) n) (N : ℕ) (e : ℤ)
    (u : ℂ → w490443 k (d + 2) n) (hy : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω)
    (hM : w490443.w887255 (fun s => (y s).1) N e u) {S : ℝ → Prop} (hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = y (circleMap 0 r θ)) → ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 →
        ∃ ρ, S ρ ∧ ∃ x : ℝ → w514595 k (d + 2) n, x 0 ∈ Ω ∧
          (∀ θ, (x θ).1 = w490443.v563462 (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))) ∧ v296056 A x (g ^ N) := by
  obtain ⟨hN, -, -, -, H, hH⟩ := hM
  obtain ⟨δ, hδ, w803591⟩ := w534312 hH
  obtain ⟨ε, hε, w005305⟩ := w534312 hy
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ ∧ 0 < ρ ∧ ρ < δ := by
    filter_upwards [hS, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  filter_upwards [(w540393 hN).eventually hρ, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r w667763 hr₀ hrε γ w056674 w006247 g hg
  obtain ⟨w372011, w150613, w013169⟩ := w667763
  set ρ := r ^ ((N : ℝ)⁻¹)
  have hr₀' : 0 < r := hr₀
  have w821099 : ρ ^ N = r := Real.rpow_inv_natCast_pow hr₀'.le hN.ne'
  have hyc : ∀ θ, ContinuousAt y (circleMap 0 r θ) ∧ y (circleMap 0 r θ) ∈ Ω := fun θ =>
    w005305 _ (circleMap_ne_center hr₀'.ne') (by rw [norm_circleMap_zero, abs_of_pos hr₀']; exact hrε)
  have w678193 : Continuous fun θ => y (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ => (hyc θ).1.comp (continuous_circleMap 0 r).continuousAt
  have hper : Function.Periodic (fun θ => y (circleMap 0 r θ)) (2 * Real.pi) := fun θ =>
    congrArg y (periodic_circleMap 0 r θ)
  have w139471 := (w570446 _ A g).1 _ w678193
  have w469849 := w139471.2 hper (w139471.1 γ w056674 w006247 hg) 0 N
  have hx : (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) = fun θ => y (circleMap 0 r (0 + N * θ)) := by
    funext θ
    rw [v206538, w821099]
  have w141222 : v296056 A (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (g ^ N) := by
    rw [hx]
    exact w469849
  have w069535 := fun θ => w803591 (circleMap 0 ρ θ) (circleMap_ne_center w150613.ne')
    (by rw [norm_circleMap_zero, abs_of_pos w150613]; exact w013169)
  have w926297 : ∀ θ, (w490443.v563462 (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))).w767388 := fun θ =>
    (((w335322 k (d + 2) n).2 _ _).2.2.1 (zpow_ne_zero e (circleMap_ne_center w150613.ne'))).2.1.2
      (w069535 θ).2.2.2.2
  have h2π : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
    have h := periodic_circleMap 0 ρ 0
    rwa [zero_add] at h
  have w706694 := w876472 k d n Q A Ω v hR (fun w : ℝ × ℂ => H (circleMap 0 ρ w.1, w.2))
    (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (fun θ => ⟨_, w926297 θ⟩) (g ^ N) ?_ ?_ ?_ ?_ ?_ w141222
  · exact ⟨ρ, w372011, _, w706694.1, fun θ => rfl, w706694.2⟩
  · refine continuous_iff_continuousAt.2 fun w => ?_
    exact ((w069535 w.1).1 w.2).1.comp (f := fun w : ℝ × ℂ => (circleMap 0 ρ w.1, w.2))
      (((continuous_circleMap 0 ρ).comp continuous_fst).prodMk continuous_snd).continuousAt
  · exact fun w => ((w069535 w.1).1 w.2).2
  · intro l
    show H (circleMap 0 ρ (2 * Real.pi), l) = H (circleMap 0 ρ 0, l)
    rw [h2π]
  · intro θ
    obtain ⟨-, hfin, h₀, h₁, -⟩ := w069535 θ
    exact ⟨hfin, h₀.symm, h₁.symm⟩
  · show y (circleMap 0 ρ 0 ^ N) ∈ Ω
    rw [v206538, w821099, mul_zero, zero_add]
    exact (hyc 0).2

private lemma w384078 {X : Type} [TopologicalSpace X] {A : v298554 X} {Ω : Set X} {e : ℤ}
    {P : (ℝ → X) → Prop} (w167228 : ∀ x g, x 0 ∈ Ω → P x → v296056 A x g →
      ∃ b, ∀ t, A.c t (g • b) = A.c t b - e) {x : ℝ → X} (hx₀ : x 0 ∈ Ω) (hx : P x)
    (hl : v296056 A x 1) : e = 0 := by
  obtain ⟨b, hb⟩ := w167228 x 1 hx₀ hx hl
  have h := hb A.t₀
  rw [one_smul] at h
  exact_mod_cast (by linarith : (e : ℝ) = 0)

theorem w662943 : w788464 := by
  intro w265778 w335322 w464681 w876472 w759378 w629000 k d n Q A Ω v hR y N e u hy hM
  have hN : 0 < N := hM.1
  have hu : AnalyticAt ℂ u 0 := hM.2.1
  have w167228 := w759378 k d n Q A Ω v hR u e hu hM.2.2.2.1
  have w121828 := @w963720 k d n Q A Ω v hR w335322 w265778.w081456 w876472 y N e u hy hM
  have w269974 : ∀ s, w490443.v563462 (s ^ (0 : ℤ)) (u s) = u s := fun s => by
    rw [zpow_zero]
    exact ((w335322 k (d + 2) n).2 (u s) 1).1
  refine ⟨?_, ?_⟩
  · filter_upwards [w121828 w167228] with r hr γ w056674 w006247 g hg
    obtain ⟨ρ, hρ, x, hx₀, hx, hl⟩ := hr γ w056674 w006247 g hg
    obtain ⟨b, hb⟩ := hρ x (g ^ N) hx₀ hx hl
    refine ⟨N, hN, b, fun t => ?_⟩
    rw [hb t]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
    ring
  · by_cases hn : (u 0).v645707
    · obtain ⟨O, hO, w791811⟩ := w464681 k d n Q A Ω v hR (u 0) hn
      have hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ θ, u (circleMap 0 ρ θ) ∈ O := by
        obtain ⟨δ, hδ, w550570⟩ := Metric.mem_nhds_iff.1 (hu.continuousAt.preimage_mem_nhds hO)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ w150613 w013169 θ
        have w576510 : 0 < ρ := w150613
        apply w550570
        rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos w576510]
        exact w013169
      filter_upwards [w121828 (w167228.and hS)] with r hr γ w056674 w006247 g hg
      obtain ⟨ρ, ⟨w610867, w873977⟩, x, hx₀, hx, hl⟩ := hr γ w056674 w006247 g hg
      show g = 1 ↔ e = 0 ∧ (u 0).v645707
      constructor
      · rintro rfl
        rw [one_pow] at hl
        exact ⟨w384078 w610867 hx₀ hx hl, hn⟩
      · rintro ⟨rfl, -⟩
        refine A.free g N hN (w791811 x (g ^ N) hx₀ (fun θ => ?_) hl)
        rw [hx θ, w269974]
        exact w873977 θ
    · have w926297 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).w767388 := by
        obtain ⟨-, -, -, -, H, hH⟩ := hM
        exact hH.mono fun s hs => hs.2.2.2.2
      filter_upwards [w121828 (w167228.and (w629000 k d n Q A Ω v hR u hu hM.2.2.1 hn w926297))]
        with r hr γ w056674 w006247 g hg
      obtain ⟨ρ, ⟨w610867, w013895⟩, x, hx₀, hx, hl⟩ := hr γ w056674 w006247 g hg
      show g = 1 ↔ e = 0 ∧ (u 0).v645707
      refine iff_of_false ?_ fun h => hn h.2
      rintro rfl
      rw [one_pow] at hl
      obtain rfl := w384078 w610867 hx₀ hx hl
      exact w013895 x 1 hx₀ (fun θ => by rw [hx θ, w269974]) hl rfl

end w439130.w705092.w494574.w561867
