import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w582082

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
open w772194 (v506607 w142498 w292380)

def w920889 (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

lemma w256032 (x : ℝ) : HasDerivAt w920889 (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma w076227 : deriv w920889 = Real.smoothTransition :=
  funext fun x => (w256032 x).deriv

lemma w475843 : ContDiff ℝ ∞ w920889 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (w256032 x).differentiableAt, ?_⟩
  rw [w076227]
  exact Real.smoothTransition.contDiff

lemma w352700 {x : ℝ} (hx : x ≤ 0) : w920889 x = 0 := by
  unfold w920889
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

lemma w412994 (x : ℝ) : 0 ≤ w920889 x := by
  rcases le_total x 0 with hx | hx
  · rw [w352700 hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

lemma w311003 {x : ℝ} (hx : 1 ≤ x) : x - 1 ≤ w920889 x := by
  unfold w920889
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..1, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable 1 x)
    (fun s hs => (Real.smoothTransition.one_of_one_le hs.1).ge)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

lemma v847862 : (2 : WithTop ℕ∞) ≤ ∞ := by simp

lemma w069511 (n : ℕ) : ContDiff ℝ ∞ (fun y : v506607 n => w142498 y) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

lemma w584610 {n : ℕ} (v : v506607 n) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end w582082

theorem w582082 : w494447 := by
  intro w537204 n B Q hB hQ w290141
  obtain ⟨w020163, ρ, w691115, w598732, w770969⟩ := hB
  obtain ⟨-, -, hchain, w654061⟩ := w537204.w292380
  have h2 := w582082.v847862
  have hN := w582082.w069511 n
  have hrs := w691115.add hN.contDiffOn
  have hrc : ContinuousOn (fun y => ρ y + w772194.w142498 y) B := hrs.continuousOn
  obtain ⟨c, hc⟩ := hQ.bddAbove_image (hrc.mono w290141)
  have w645461 : ∀ y ∈ Q, ρ y + w772194.w142498 y ≤ c := fun y hy => hc (Set.mem_image_of_mem _ hy)
  set G : Set (w772194.v506607 n) := B ∩ (fun y => ρ y + w772194.w142498 y) ⁻¹' Set.Iio (c + 2)
    with w281082
  have hK := w770969 (c + 2)
  have w733795 : {y ∈ B | ρ y ≤ c + 2} ⊆ B := fun y hy => hy.1
  have w721836 : IsClosed ({y ∈ B | ρ y ≤ c + 2} ∩
      (fun y => ρ y + w772194.w142498 y) ⁻¹' Set.Iic (c + 2)) :=
    (hrc.mono w733795).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have hK' := hK.of_isClosed_subset w721836 Set.inter_subset_left
  have hGK : G ⊆ {y ∈ B | ρ y ≤ c + 2} ∩ (fun y => ρ y + w772194.w142498 y) ⁻¹' Set.Iic (c + 2) := by
    intro y hy
    have h0 := w582082.w584610 y
    have h1 : ρ y + w772194.w142498 y < c + 2 := hy.2
    exact ⟨⟨hy.1, by linarith⟩, Set.mem_Iic.2 h1.le⟩
  have w675883 := closure_minimal hGK w721836
  have w052155 : ∀ y ∈ B, ∀ v,
      w772194.w292380 (fun z => w582082.w920889 (ρ z + w772194.w142498 z - c)) y v =
      Real.smoothTransition (ρ y + w772194.w142498 y - c) *
        (w772194.w292380 ρ y v + w772194.w142498 v) +
      deriv Real.smoothTransition (ρ y + w772194.w142498 y - c) *
        ‖w772194.v809484 (fun z => ((ρ z + w772194.w142498 z - c : ℝ) : ℂ)) y v‖ ^ 2 := by
    intro y hy v
    have w046161 : ContDiffAt ℝ 2 ρ y := (w691115.contDiffAt (w020163.mem_nhds hy)).of_le h2
    have w451763 : ContDiffAt ℝ 2 (fun z : w772194.v506607 n => w772194.w142498 z) y :=
      hN.contDiffAt.of_le h2
    have w932241 : ContDiffAt ℝ 2 (fun z => ρ z + w772194.w142498 z) y := w046161.add w451763
    have e1 := w537204.second.w074797 n (fun z => ρ z + w772194.w142498 z) (fun _ => c) c y v w932241
      contDiffAt_const
    have e2 := w537204.second.w074797 n ρ w772194.w142498 c y v w046161 w451763
    have w694113 : w772194.w292380 (fun z => ρ z + w772194.w142498 z - c) y v =
        w772194.w292380 ρ y v + w772194.w142498 v := by
      have := e1.2.1
      rw [e1.2.2.2.1, e2.1, (w654061 n y v).1] at this
      calc w772194.w292380 (fun z => ρ z + w772194.w142498 z - c) y v = _ := this
        _ = _ := by ring
    have hfy : ContDiffAt ℝ 2 (fun z => ρ z + w772194.w142498 z - c) y := w932241.sub contDiffAt_const
    have w033666 := hchain (w772194.v506607 n) w582082.w920889 (fun z => ρ z + w772194.w142498 z - c) y v
      hfy (w582082.w475843.contDiffAt.of_le h2)
    rw [w582082.w076227, w694113] at w033666
    exact w033666
  refine ⟨G, fun y => w582082.w920889 (ρ y + w772194.w142498 y - c),
    hrc.isOpen_inter_preimage w020163 isOpen_Iio, ?_, hK'.of_isClosed_subset isClosed_closure w675883,
    fun y hy => (w675883 hy).1.1, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨w290141 hy, show ρ y + w772194.w142498 y < c + 2 by linarith [w645461 y hy]⟩
  · exact w582082.w475843.comp_contDiffOn (hrs.sub contDiffOn_const)
  · intro y hy
    exact w582082.w352700 (by linarith [w645461 y hy])
  · intro y hy
    refine ⟨w582082.w412994 _, fun v => ?_⟩
    rw [w052155 y hy v]
    have h1 := Real.smoothTransition.nonneg (ρ y + w772194.w142498 y - c)
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + w772194.w142498 y - c)
    have h3 := w598732 y hy v
    have h4 := w582082.w584610 v
    exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg hd (sq_nonneg _))
  · intro y hy
    have hy2 : 2 ≤ ρ y + w772194.w142498 y - c := by
      have h : ¬ (ρ y + w772194.w142498 y < c + 2) := fun h => hy.2 ⟨hy.1, h⟩
      linarith [not_lt.1 h]
    have hr1 := w582082.w311003 (by linarith : (1 : ℝ) ≤ ρ y + w772194.w142498 y - c)
    refine ⟨by linarith, fun v => ?_⟩
    rw [w052155 y hy.1 v, Real.smoothTransition.one_of_one_le (by linarith)]
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + w772194.w142498 y - c)
    have h3 := w598732 y hy.1 v
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _)))
    linarith

end w439130.w705092.v651840
