import P.M11240

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w438592.w107505.w216001

open w439130.w772194

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma v153175 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
  (hf.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by norm_num)

private lemma w741853 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    DifferentiableAt ℝ (fderiv ℝ f) y :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private lemma w429115 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [v153175 hf, v153175 hg] with z hfz w101753
    exact fderiv_add hfz w101753
  rw [h.fderiv_eq]
  exact fderiv_add (w741853 hf) (w741853 hg)

private lemma w761132 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f - g)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f - g) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [v153175 hf, v153175 hg] with z hfz w101753
    exact fderiv_sub hfz w101753
  rw [h.fderiv_eq]
  exact fderiv_sub (w741853 hf) (w741853 hg)

theorem w931118 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    w292380 (f + g) y v = w292380 f y v + w292380 g y v := by
  simp only [w292380, w429115 hf hg]
  simp
  ring

private lemma w814997 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    w292380 (f - g) y v = w292380 f y v - w292380 g y v := by
  simp only [w292380, w761132 hf hg]
  simp
  ring

theorem w217549 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (c : ℝ) (v : E) :
    w292380 (fun z => c * f z) y v = c * w292380 f y v := by
  have h : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [v153175 hf] with z hz
    exact fderiv_const_mul hz c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (w741853 hf) c
  simp only [w292380, h.fderiv_eq, h2]
  simp
  ring

private lemma w064528 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hm : IsLocalMin f y) (u : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) y u u := by
  by_contra hneg
  rw [not_le] at hneg
  set L := fderiv ℝ (fderiv ℝ f) y
  set g : ℝ → ℝ := fun t => fderiv ℝ f (y + t • u) u with hg
  have w706694 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => y + t • u) u x := fun x => by
    simpa using ((hasDerivAt_id x).smul_const u).const_add y
  have hL : HasFDerivAt (fderiv ℝ f) L y := (w741853 hf).hasFDerivAt
  have hg0 : g 0 = 0 := by simp [hg, hm.fderiv_eq_zero]
  have hgd : HasDerivAt g (L u u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • u)) (L u) 0 := by
      have hL' : HasFDerivAt (fderiv ℝ f) L (y + (0 : ℝ) • u) := by simpa using hL
      exact hL'.comp_hasDerivAt (0 : ℝ) (w706694 0)
    have := h1.clm_apply (hasDerivAt_const (0 : ℝ) u)
    simpa [hg] using this
  have w644463 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    have hs := hgd.tendsto_slope_zero_right
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
      hs.eventually (gt_mem_nhds hneg)
    filter_upwards [this, self_mem_nhdsWithin] with t ht w217079
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    exact (mul_neg_iff.mp ht).elim (fun h => h.2) fun h => absurd h.1 (not_lt.mpr (inv_pos.mpr w217079).le)
  have hcont : Continuous fun t : ℝ => y + t • u := by fun_prop
  have htend : Tendsto (fun t : ℝ => y + t • u) (𝓝 0) (𝓝 y) := by simpa using hcont.tendsto 0
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (y + t • u) :=
    htend.eventually (v153175 hf)
  have w159613 : ∀ᶠ t in 𝓝 (0 : ℝ), f y ≤ f (y + t • u) := htend.eventually hm
  obtain ⟨a, ha, hA⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and w159613)
  obtain ⟨b, hb, hB⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp w644463)
  set t := min (a / 2) (b / 2) with ht
  have w217079 : 0 < t := lt_min (half_pos ha) (by have := hb; simp at this; linarith)
  have w802162 : t < b := by
    have : (0 : ℝ) < b := by simpa using hb
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have w630299 : ∀ s ∈ Icc 0 t, s ∈ ball (0 : ℝ) a := fun s hs => by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha))
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (y + s • u)) g w217079
    (fun s hs => ((hA s (w630299 s hs)).1.hasFDerivAt.comp_hasDerivAt s (w706694 s)).continuousAt.continuousWithinAt)
    (fun s hs => by
      exact (hA s (w630299 s (Ioo_subset_Icc_self hs))).1.hasFDerivAt.comp_hasDerivAt s (w706694 s))
  have w783857 : g c < 0 := hB ⟨hc.1, lt_trans hc.2 w802162⟩
  have hft := (hA t (w630299 t ⟨w217079.le, le_rfl⟩)).2
  rw [hcs] at w783857
  simp only [zero_smul, add_zero, sub_zero] at w783857
  have : f (y + t • u) - f y < 0 := by
    have := div_neg_iff.mp w783857
    rcases this with h | h
    · exact absurd h.2 (not_lt.mpr w217079.le)
    · exact h.1
  linarith

theorem w103561 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hm : IsLocalMin f y) (v : E) :
    0 ≤ w292380 f y v := by
  unfold w292380
  have := w064528 hf hm v
  have := w064528 hf hm (I • v)
  positivity

theorem w759261 {w ψ : E → ℝ} {y : E} (hw : ContDiffAt ℝ 2 w y) (hψ : ContDiffAt ℝ 2 ψ y)
    (hm : IsLocalMax (w - ψ) y) (v : E) : w292380 w y v ≤ w292380 ψ y v := by
  have w159613 : IsLocalMin (ψ - w) y := by
    have := hm.neg
    simpa [neg_sub, Pi.neg_def, Pi.sub_def] using this
  have := w103561 (hψ.sub hw) w159613 v
  rw [show (fun x => ψ x - w x) = ψ - w from rfl, w814997 hψ hw] at this
  linarith

variable {n : ℕ}

private lemma w555224 (g : v506607 n → ℂ) (y w : v506607 n) (r : ℝ) :
    w117638 g y (r • w) = r * w117638 g y w := by
  simp only [w117638]
  rw [show I • (r • w) = r • (I • w) from smul_comm _ _ _, map_smul, map_smul]
  simp only [Complex.real_smul]
  ring

private lemma w246403 (g : v506607 n → ℂ) (y w : v506607 n) : w117638 g y (I • w) = -I * w117638 g y w := by
  simp only [w117638, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring_nf
  rw [I_sq]
  ring

private lemma w766241 (g : v506607 n → ℂ) (y w z : v506607 n) : w117638 g y (w + z) = w117638 g y w + w117638 g y z := by
  simp only [w117638, smul_add, map_add]
  ring

private lemma w888775 (g : v506607 n → ℂ) (y w : v506607 n) (c : ℂ) :
    w117638 g y (c • w) = (starRingEnd ℂ) c * w117638 g y w := by
  have hc : c • w = (c.re : ℝ) • w + (c.im : ℝ) • (I • w) := by
    conv_lhs => rw [← re_add_im c]
    rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul]
    congr 1
    exact smul_comm _ _ _
  rw [hc, w766241, w555224, w555224, w246403]
  apply Complex.ext <;> simp

private lemma w561385 (g : v506607 n → ℂ) (y v : v506607 n) :
    w117638 g y v = ∑ j, (starRingEnd ℂ) (v j) * w117638 g y (w984732 j) := by
  have w573381 : v = ∑ j, v j • w984732 j := by
    ext i
    simp [w984732, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [w573381]
  have : ∀ s : Finset (Fin n), w117638 g y (∑ j ∈ s, v j • w984732 j) = ∑ j ∈ s, (starRingEnd ℂ) (v j) * w117638 g y (w984732 j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have := w555224 g y 0 0
      simpa using this
    | insert a s w994966 ih => rw [Finset.sum_insert w994966, Finset.sum_insert w994966, w766241, w888775, ih]
  exact this _

theorem w247228 {g : v506607 n → ℂ} {y : v506607 n} (_hg : DifferentiableAt ℝ g y) (v : v506607 n) :
    ‖w117638 g y v‖ ^ 2 ≤ (∑ j, ‖w117638 g y (w984732 j)‖ ^ 2) * w142498 v := by
  rw [w561385]
  have h1 : ‖∑ j, (starRingEnd ℂ) (v j) * w117638 g y (w984732 j)‖ ≤ ∑ j, ‖v j‖ * ‖w117638 g y (w984732 j)‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) fun j => ‖w117638 g y (w984732 j)‖
  calc ‖∑ j, (starRingEnd ℂ) (v j) * w117638 g y (w984732 j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖w117638 g y (w984732 j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = _ := by rw [w142498, mul_comm]

end w439130.w772194.w438592.w107505.w216001
