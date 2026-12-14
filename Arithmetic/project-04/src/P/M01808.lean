import P.M61363
import P.M00542
import P.M65169
import P.M80399
import P.M26253
import P.M98231

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open w439130.w772194.w438592.w465949

namespace w439130.w772194


theorem w943231 : w465949 := by
  intro hG w932139 w686387 w204204 w436837 N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, w784983, w664868, hfr⟩ := w344045.w087976 w686387 w436837 C.toCone ρ T hρ
  obtain ⟨s₀, hs₀, w365541⟩ := w013329.w492830 w204204 C δ φ ρ T hφ hρ η hη
  have w277322 := (w204204 N n C δ φ hφ).2.2.2
  have w066716 := (w204204 N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min w784983 hs₀)] with s hs
  intro X B L V Y hX hV hY
  obtain ⟨F, hF⟩ := hfr X B L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have w429891 : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have w226183 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  obtain ⟨W, R, -, w297935⟩ := hY.2
  have w206874 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (ball_subset_ball w664868 ht) z hz).1
  have w597482 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (w297935 t (ball_subset_ball w664868 ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self w784983
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (w297935 0 (ball_subset_ball w664868 h0)).2.1 z hz
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => w102475 δ φ (Y t z) (F t z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.v867252 δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - w102475 δ φ (X 0) (F 0 0) := by
    intro t ht
    subst hP
    rw [w277322 (Y t) (F t) (fun z hz => (w206874 t ht z hz).comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => ((hF t ht).1 z hz).2), w597482 t ht, (hF t ht).2]
  have w785420 : C.v867252 δ φ X = Real.circleAverage (P 0) 0 1 - w102475 δ φ (X 0) (F 0 0) := by
    subst hP
    rw [w277322 X (F 0) hX.2.1.1 (fun z hz => ((hF 0 h0).1 z hz).1.comp (analyticAt_const.prod analyticAt_id))
      (fun z hz => by rw [← hYX z hz]; exact ((hF 0 h0).1 z hz).2)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have w760918 : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball w429891 hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact w013329.w528689 w932139 C.toCone δ φ hφ _ Y F
      (fun p hp => (w206874 p.1 (w760918 p hp).1 p.2 (w760918 p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (w760918 p hp).1).1 p.2 (w760918 p hp).2).1.continuousAt.continuousWithinAt)
      (fun p hp => ((hF p.1 (w760918 p hp).1).1 p.2 (w760918 p hp).2).2)
  have habs : |s| = s := abs_of_pos hs0
  have w573077 : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := w354787.w116943 P s w573077
  have w264578 := w284420.w547083 P s w573077
  have w480800 : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have w580874 := w013329.w728249 w204204 C δ φ T hφ X B L V hX hV
  have hK : EqOn (fun t => C.v867252 δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - w102475 δ φ (X 0) (F 0 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball w429891 ht)
  have w427263 : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - w102475 δ φ (X 0) (F 0 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 w427263, ?_⟩
  have w167635 : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.v489398 δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have w100591 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have w745081 : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have w388665 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) (w206874 _ (hmem u hu) z w100591) (w745081 u)
    have w594631 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => F ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => F p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z)) ((hF _ (hmem u hu)).1 z w100591).1 (w745081 u)
    have w169691 : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u,
        C.w012146 (Y ((s : ℂ) * v) z) (F ((s : ℂ) * v) z) := fun u hu =>
      Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v w573381 => ((hF _ w573381).1 z w100591).2
    have w513829 := w967866.w195597 hG (fun u => w102475 δ φ (Y ((s : ℂ) * u) z) (F ((s : ℂ) * u) z)) (s ^ 2 * (C.v489398 δ φ (X z) (V z) + η))
      (fun u hu => (w066716 _ _ u (w388665 u hu) (w594631 u hu) (w169691 u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(w066716 _ _ u (w388665 u hu') (w594631 u hu') (w169691 u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, w013329.w569887]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply w365541 X B L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at w513829 ⊢
    linarith
  have w428581 : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.v489398 δ φ (X z) (V z) + η)) 0 1 :=
    (w480800.add (continuousOn_const.mul (w580874.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono w264578 w428581 w167635
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.v489398 δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.v489398 δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := w480800.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.v489398 δ φ (X z) (V z)) 0 1 := w580874.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.v489398 δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (w580874.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.v489398 δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.v489398 δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, w785420]
  linarith

end w439130.w772194
