import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w238023
open w439130.w772194
variable {n : ℕ} (Z : v748001 n) {Ω : Set (v506607 (n + 1))} {root : v506607 (n + 1) → ℂ}

private theorem w568532 : Continuous fun q : v506607 (n + 1) => Fin.tail q :=
  continuous_pi fun i => continuous_apply i.succ

theorem w707536 (hS : w823593) (w976298 : IsOpen Ω) (w432456 : DifferentiableOn ℂ root Ω)
    (w557215 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.w715738) {U : Set (v506607 n)} {t : v506607 n → ℂ} (ht : Z.w166675 U t)
    {q : v506607 (n + 1)} (hq : q ∈ Ω) (w908310 : Fin.tail q ∈ U) (hqt : root q = t (Fin.tail q)) :
    ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') := by
  have hp : (Fin.tail q, root q) ∈ Z.w715738 := w557215 q hq
  have h2 := (hS n 0 0 Z Fin.elim0).2.1 _ hp U t ht w908310 hqt.symm
  have hcont : ContinuousAt (fun q' : v506607 (n + 1) => (Fin.tail q', root q')) q :=
    w568532.continuousAt.prodMk (w432456.continuousOn.continuousAt (w976298.mem_nhds hq))
  have hT : Tendsto (fun q' : v506607 (n + 1) => (Fin.tail q', root q')) (𝓝 q) (𝓝[Z.w715738] (Fin.tail q, root q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, Filter.eventually_of_mem (w976298.mem_nhds hq) fun q' hq' => w557215 q' hq'⟩
  filter_upwards [hT.eventually h2] with q' h using h.symm

theorem w491511 (hS : w823593) {p : v506607 n × ℂ} (hp : p ∈ Z.w715738) :
    ∃ U t, Z.w166675 U t ∧ p.1 ∈ U ∧ t p.1 = p.2 := by
  obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
  obtain ⟨-, -, t, ht, htp, -⟩ := ha p hp
  refine ⟨_, t, ht, mem_ball_self ?_, htp⟩
  have hd : 0 < ‖MvPolynomial.eval p.1 Z.w739387‖ := norm_pos_iff.mpr hp.2
  have hn : 0 ≤ w142498 p.1 := Finset.sum_nonneg fun i _ => by positivity
  unfold v748001.w938749
  exact pow_pos (div_pos hd (pow_pos (by linarith) _)) _

private theorem w794763 (hS : w823593) (w976298 : IsOpen Ω) (w432456 : DifferentiableOn ℂ root Ω)
    (w557215 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.w715738) (w : v506607 n × ℂ → ℝ) {q : v506607 (n + 1)} (hq : q ∈ Ω) :
    ∃ U t, Z.w166675 U t ∧ Fin.tail q ∈ U ∧
      ∀ᶠ q' in 𝓝 q, w (Fin.tail q', root q') = w (Fin.tail q', t (Fin.tail q')) := by
  obtain ⟨U, t, ht, hU, w710418⟩ := w491511 Z hS (w557215 q hq)
  refine ⟨U, t, ht, hU, ?_⟩
  filter_upwards [w707536 Z hS w976298 w432456 w557215 ht hq hU w710418.symm] with q' h
  rw [h]

private def v532100 (q v : v506607 (n + 1)) : v506607 1 → v506607 (n + 1) :=
  fun s => q + (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) s

private theorem w122739 (q v : v506607 (n + 1)) (s : v506607 1) : v532100 q v s = q + s 0 • v := rfl

theorem w876724 (hS : w823593) (hL : w566298) (hP : w743135) (w976298 : IsOpen Ω)
    (w432456 : DifferentiableOn ℂ root Ω) (w557215 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.w715738) {w : v506607 n × ℂ → ℝ}
    (hw : Z.w398980 w) : w735272 Ω fun q => w (Fin.tail q, root q) := by
  set W : v506607 (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with w591657
  have w696798 : w668776 Ω W := by
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨U, t, ht, hU, heq⟩ := w794763 Z hS w976298 w432456 w557215 w hq
      have hf : UpperSemicontinuousAt (fun ξ => w (ξ, t ξ)) (Fin.tail q) :=
        fun y hy => by
          have h0 := (hw U t ht).1.1 _ hU y hy
          rwa [nhdsWithin_eq_nhds.mpr (ht.1.mem_nhds hU)] at h0
      have hc : UpperSemicontinuousAt ((fun ξ => w (ξ, t ξ)) ∘ fun q : v506607 (n + 1) => Fin.tail q) q :=
        hf.comp w568532.continuousAt
      refine UpperSemicontinuousAt.upperSemicontinuousWithinAt _ ?_
      intro y hy
      have hy' : (fun ξ => w (ξ, t ξ)) (Fin.tail q) < y := by
        have h0 := heq.self_of_nhds
        change w (Fin.tail q, root q) < y at hy
        rw [h0] at hy; exact hy
      filter_upwards [hc y hy', heq] with q' h1 h2
      simp only [Function.comp_apply] at h1
      change w (Fin.tail q', root q') < y
      rw [h2]; exact h1
    · obtain ⟨U, t, ht, hU, heq⟩ := w794763 Z hS w976298 w432456 w557215 w hq
      obtain ⟨b, hb⟩ := (hw U t ht).1.2 _ hU
      refine ⟨b, ?_⟩
      filter_upwards [w568532.continuousAt.eventually hb, heq] with q' h1 h2
      rw [w591657]; dsimp only; rw [h2]; exact h1
  refine (hP (n + 1) Ω W w976298 w696798).mp ?_
  intro q hq ψ hψ hmax v
  obtain ⟨U, t, ht, hU, heq⟩ := w794763 Z hS w976298 w432456 w557215 w hq
  set f : v506607 n → ℝ := fun ξ => w (ξ, t ξ) with w388461
  have w990879 : w735272 U f := (hP n U f ht.1 (hw U t ht).1).mp (hw U t ht).2
  set ℓ : v506607 1 → v506607 n := fun s => Fin.tail q + s 0 • Fin.tail v with hℓ
  have w033673 : Continuous ℓ := continuous_const.add ((continuous_apply 0).smul continuous_const)
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ball (0 : v506607 1) ε ⊆ ℓ ⁻¹' U :=
    Metric.isOpen_iff.mp (ht.1.preimage w033673) 0 (by simpa [hℓ] using hU)
  set Ω₁ : Set (v506607 1) := ball 0 ε
  set u : v506607 1 → ℝ := f ∘ ℓ with w657862
  have w097819 : ∀ s, Fin.tail (v532100 q v s) = ℓ s := fun s => rfl
  have w110579 : ∀ (y₁ v₁ : v506607 1) (ζ : ℂ), ℓ (y₁ + ζ • v₁) = ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) := by
    intro y₁ v₁ ζ; ext i; simp only [hℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have huw : w668776 Ω₁ u := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have h1 : UpperSemicontinuousWithinAt f U (ℓ s) := w990879.1.1 _ (hεU hs)
      intro y hy
      have := (h1 y hy)
      exact (w033673.continuousWithinAt.tendsto_nhdsWithin (fun s' hs' => hεU hs')).eventually this
    · obtain ⟨b, hb⟩ := w990879.1.2 _ (hεU hs)
      exact ⟨b, w033673.continuousAt.eventually hb⟩
  have w962891 : w735272 Ω₁ u := by
    refine ⟨huw, fun y₁ v₁ hdisc => ?_⟩
    have w660186 : ∀ ζ ∈ closedBall (0 : ℂ) 1, ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) ∈ U := by
      intro ζ hζ; rw [← w110579]; exact hεU (hdisc ζ hζ)
    have := w990879.2 (ℓ y₁) (v₁ 0 • Fin.tail v) w660186
    simpa only [w657862, Function.comp_apply, w110579] using this
  have w935917 : w871701 Ω₁ u := (hP 1 Ω₁ u isOpen_ball huw).mpr w962891
  have hLc : Continuous (v532100 q v) := by
    unfold v532100; fun_prop
  have w262360 : v532100 q v 0 = q := by simp [w122739]
  have w226897 : ContDiff ℝ ∞ (ψ ∘ v532100 q v) := by
    refine hψ.comp ?_
    unfold v532100
    exact contDiff_const.add (ContinuousLinearMap.contDiff ((ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v).restrictScalars ℝ))
  have w320769 : IsLocalMax (u - ψ ∘ v532100 q v) 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : v506607 1), (W - ψ) (v532100 q v s) ≤ (W - ψ) q := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, w262360] at this
      exact this.eventually hmax
    have h2 : ∀ᶠ s in 𝓝 (0 : v506607 1), W (v532100 q v s) = u s := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, w262360] at this
      filter_upwards [this.eventually heq] with s hs
      exact hs
    have w190203 : W q = u 0 := by
      have := heq.self_of_nhds
      simp only [w657862, Function.comp_apply, hℓ, Pi.zero_apply, zero_smul, add_zero]
      exact this
    filter_upwards [h1, h2] with s hs1 w344415
    simp only [Pi.sub_apply, Function.comp_apply] at hs1 ⊢
    rw [← w344415, ← w190203, w262360]; exact hs1
  have key := w935917 0 (mem_ball_self hε) (ψ ∘ v532100 q v) w226897 w320769 (Pi.single 0 1)
  have hchain := hL.2.1 (v506607 1) (v506607 (n + 1)) ψ (v532100 q v) 0 (Pi.single 0 1)
    ((hψ.contDiffAt).of_le (by simp)) (by
      unfold v532100
      exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _))
  have hd : fderiv ℂ (v532100 q v) 0 (Pi.single 0 1) = v := by
    have : HasFDerivAt (v532100 q v) (ContinuousLinearMap.smulRight
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) 0 := by
      unfold v532100
      exact (ContinuousLinearMap.hasFDerivAt _).const_add q
    rw [this.fderiv]; simp
  rw [hchain, w262360, hd] at key
  exact key

end w439130.w772194.w238023
