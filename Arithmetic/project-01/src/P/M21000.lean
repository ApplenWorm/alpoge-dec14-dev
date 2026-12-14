import P.M98322
import P.M00542
import P.M80399
import P.M48704
import P.M26253
import P.M98231

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open w439130.w772194.w438592.w465949
open w439130.w772194.v795747.w438592.w465949

namespace w439130.w772194.v795747

variable {N n : ℕ}

private theorem w813733 {P : ℕ} (u v : v506607 P) : ‖u ⬝ᵥ v‖ ≤ P * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖u i * v i‖ ≤ ∑ _i : Fin P, ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = P * (‖u‖ * ‖v‖) := by simp

private theorem w944407 {m P : ℕ} (l w v : Fin m → v506607 P) (A ε : ℝ)
    (hl : ∀ a, ‖l a‖ ≤ A) (w637352 : ∀ a b, l a ⬝ᵥ w b = if a = b then 1 else 0)
    (w573381 : ∀ b, ‖w b - v b‖ ≤ ε) (hA : 0 ≤ A) (w740289 : m * (P * (A * ε)) ≤ 1 / 2) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have w036682 : ∀ a, g a = ∑ b, g b * (l a ⬝ᵥ (w b - v b)) := by
    intro a
    have h1 : l a ⬝ᵥ (∑ b, g b • v b) = 0 := by rw [hg, dotProduct_zero]
    rw [dotProduct_sum] at h1
    simp only [dotProduct_smul, smul_eq_mul] at h1
    simp only [dotProduct_sub, mul_sub, Finset.sum_sub_distrib, h1, sub_zero, w637352]
    simp
  have hb : ∀ a, ‖g a‖ ≤ ‖g‖ / 2 := by
    intro a
    rw [w036682 a]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖g b * (l a ⬝ᵥ (w b - v b))‖ ≤ ∑ _b : Fin m, ‖g‖ * (P * (A * ε)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul]
          refine mul_le_mul (norm_le_pi_norm g b) ?_ (norm_nonneg _) (norm_nonneg _)
          refine (w813733 _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hl a) (w573381 b) (norm_nonneg _) hA) (Nat.cast_nonneg _)
      _ = ‖g‖ * (m * (P * (A * ε))) := by simp; ring
      _ ≤ ‖g‖ * (1 / 2) := mul_le_mul_of_nonneg_left w740289 (norm_nonneg _)
      _ = ‖g‖ / 2 := by ring
  have hg0 : ‖g‖ ≤ ‖g‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 hb
  have w101753 : ‖g‖ = 0 := le_antisymm (by linarith [norm_nonneg g]) (norm_nonneg g)
  intro a
  have := norm_le_pi_norm g a
  rw [w101753] at this
  exact norm_le_zero_iff.1 this

private theorem w569921 (C : Pair N n) :
    Continuous (fun p : v506607 N × (Fin n → v506607 C.R) => C.v157218 p.1 p.2) := by
  refine continuous_pi fun b => ?_
  refine Fin.cases ?_ (fun j => ?_) b
  · simp only [Pair.v157218, Fin.cons_zero]
    exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
  · simp only [Pair.v157218, Fin.cons_succ]
    refine continuous_pi fun l => ?_
    simp only [v279246]
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun a : v506607 N × (Fin n → v506607 C.R) => a.2 j i := by fun_prop
    exact h1.mul ((MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst)

private theorem w315700 (C : Pair N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ s₁ > 0, s₁ ≤ ρ ∧ ∀ (X : ℂ → v506607 N) c L (V : ℂ → v506607 N) Y, C.w362971 T X c L → w646351 T V →
      C.w505523 ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₁, ∀ z ∈ closedBall (0 : ℂ) 1, C.v359387 (Y t z) (c z) := by
  set T₁ : ℝ := max T 1 with hT₁
  have w343213 : 1 ≤ T₁ := le_max_right _ _
  have w756163 : 0 < T₁ := by linarith
  have w232907 : T ≤ T₁ := le_max_left _ _
  set ε : ℝ := 1 / (2 * (((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁))) with hε
  have w880922 : 0 < ε := by positivity
  have w740289 : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ 1 / 2 := by
    have h1 : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε := by
      push_cast
      have : (C.P : ℝ) * (T₁ * ε) ≤ ((C.P : ℝ) + 1) * T₁ * ε := by nlinarith
      nlinarith
    have h2 : ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε = 1 / 2 := by
      rw [hε]; field_simp
    linarith
  set S := closedBall (0 : v506607 N × (Fin n → v506607 C.R)) (T₁ + 1) with hS
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous (w569921 C).continuousOn) ε w880922
  set s₁ : ℝ := min (min ρ 1) (min δ₁ 1 / (3 * T₁)) with hs₁
  have w798094 : 0 < s₁ := lt_min (lt_min hρ one_pos) (by positivity)
  refine ⟨s₁, w798094, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  intro X c L V Y hX hV hY t ht z hz
  have ht' : ‖t‖ < s₁ := by simpa using ht
  have w537519 : ‖t‖ < ρ := ht'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have w038255 : ‖t‖ < 1 := ht'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have w974696 : 3 * T₁ * ‖t‖ < min δ₁ 1 := by
    have h := ht'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have w802162 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; exact w537519
  obtain ⟨w206874, W, R, hW, hR⟩ := hY
  obtain ⟨w307251, w706453, -⟩ := hR t w802162
  have w861617 : ‖X z‖ ≤ T₁ := (hX.2.1.2.1 z hz).trans w232907
  have hcz : ‖c z‖ ≤ T₁ := (hX.2.2.1.2.1 z hz).trans w232907
  have w050157 : ‖V z‖ ≤ T₁ := (hV.2.1 z hz).trans w232907
  have w937041 : ‖W z‖ ≤ T₁ := (hW.2.1 z hz).trans w232907
  have w184270 : ‖R t z‖ ≤ T₁ := (w307251.2.1 z hz).trans w232907
  have hdiff : ‖Y t z - X z‖ ≤ 3 * T₁ * ‖t‖ := by
    rw [w706453 z hz]
    have heq : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by
      abel
    rw [heq]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    have h2 : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith
    have h3 : ‖t‖ ^ 3 ≤ ‖t‖ := by nlinarith
    calc ‖t • V z + t ^ 2 • W z + t ^ 3 • R t z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * T₁ + ‖t‖ ^ 3 * T₁ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [norm_smul]; exact mul_le_mul_of_nonneg_left w050157 h0
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left w937041 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left w184270 (by positivity)
      _ ≤ 3 * T₁ * ‖t‖ := by nlinarith
  have w110546 : ‖Y t z - X z‖ < δ₁ := by linarith [min_le_left δ₁ 1]
  have w469865 : ‖Y t z - X z‖ < 1 := by linarith [min_le_right δ₁ 1]
  have w956671 : (X z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by linarith) (by linarith)
  have w233430 : (Y t z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ (by linarith)
    have := norm_le_insert' (Y t z) (X z)
    linarith
  have hdist : dist (X z, c z) (Y t z, c z) < δ₁ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, norm_sub_rev]
    exact max_lt w110546 hδ₁
  have w337904 := hU _ w956671 _ w233430 hdist
  rw [dist_eq_norm] at w337904
  refine ⟨(w206874 t w802162 z hz).2, ?_⟩
  refine w944407 (L z) (C.v157218 (X z) (c z)) (C.v157218 (Y t z) (c z)) T₁ ε
    (fun a => (norm_le_pi_norm (L z) a).trans ((hX.2.2.2.2.1 z hz).trans w232907)) (hX.1 z hz).2
    (fun b => ?_) w756163.le w740289
  have := norm_le_pi_norm (C.v157218 (X z) (c z) - C.v157218 (Y t z) (c z)) b
  rw [Pi.sub_apply] at this
  exact this.trans w337904.le

private theorem w569887 (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (y V : v506607 N) (r : ℝ) :
    C.v489398 δ φ y (r • V) = r ^ 2 * C.v489398 δ φ y V := by
  unfold w109341.v489398
  rw [w013329.w214614, w013329.w395269, w013329.w235385]
  ring

theorem w943231 : w465949 := by
  intro hG w932139 w686387 w204204 N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, w784983, w664868, w156263⟩ := w315700 C.toPair ρ T hρ
  obtain ⟨s₀, hs₀, w365541⟩ := w126474.w492830 w204204 C δ φ ρ T hφ hρ η hη
  have w277322 := (w204204 N n C δ φ hφ).2.2.2
  have w066716 := (w204204 N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min w784983 hs₀)] with s hs
  intro X c L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have w429891 : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have w226183 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  have hb := w156263 X c L V Y hX hV hY
  have w794749 : ball (0 : ℂ) ρ₁ ⊆ ball (0 : ℂ) ρ := ball_subset_ball w664868
  obtain ⟨W, R, -, w297935⟩ := hY.2
  have w206874 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (w794749 ht) z hz).1
  have w597482 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (w297935 t (w794749 ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self w784983
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (w297935 0 (w794749 h0)).2.1 z hz
  have hcan : AnalyticOnNhd ℂ c (closedBall 0 1) := hX.2.2.1.1
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => C.w102475 δ φ (Y t z) (c z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.v867252 δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - C.w102475 δ φ (X 0) (c 0) := by
    intro t ht
    subst hP
    rw [w277322 (Y t) c (fun z hz => (w206874 t ht z hz).comp (analyticAt_const.prod analyticAt_id)) hcan
      (fun z hz => hb t ht z hz), w597482 t ht]
  have w785420 : C.v867252 δ φ X = Real.circleAverage (P 0) 0 1 - C.w102475 δ φ (X 0) (c 0) := by
    subst hP
    rw [w277322 X c hX.2.1.1 hcan (fun z hz => by rw [← hYX z hz]; exact hb 0 h0 z hz)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have w760918 : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball w429891 hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact w126474.w528689 w932139 C.toPair δ φ hφ _ Y c
      (fun p hp => (w206874 p.1 (w760918 p hp).1 p.2 (w760918 p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hcan p.2 (w760918 p hp).2).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt)
      (fun p hp => hb p.1 (w760918 p hp).1 p.2 (w760918 p hp).2)
  have habs : |s| = s := abs_of_pos hs0
  have w573077 : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := w354787.w116943 P s w573077
  have w264578 := w284420.w547083 P s w573077
  have w480800 : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have w580874 := w126474.w728249 w204204 C δ φ T hφ X c L V hX hV
  have hK : EqOn (fun t => C.v867252 δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - C.w102475 δ φ (X 0) (c 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball w429891 ht)
  have w427263 : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - C.w102475 δ φ (X 0) (c 0)) 0 s :=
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
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z))
        (w206874 _ (hmem u hu) z w100591) (w745081 u)
    have hbu : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u, C.v359387 (Y ((s : ℂ) * v) z) ((fun _ : ℂ => c z) v) :=
      fun u hu => Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v w573381 => hb _ w573381 z w100591
    have w513829 := w967866.w195597 hG (fun u => C.w102475 δ φ (Y ((s : ℂ) * u) z) (c z))
      (s ^ 2 * (C.v489398 δ φ (X z) (V z) + η))
      (fun u hu => (w066716 _ (fun _ => c z) u (w388665 u hu) analyticAt_const (hbu u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(w066716 _ (fun _ => c z) u (w388665 u hu') analyticAt_const (hbu u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, w569887]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply w365541 X c L V Y hX hV hY _ _ z hz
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

end w439130.w772194.v795747
