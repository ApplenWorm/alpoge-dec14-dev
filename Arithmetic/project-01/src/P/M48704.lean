import P.M98322
import P.M80399

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open w439130.w772194.w438592.w465949

namespace w439130.w772194.v795747.w438592.w465949.w126474

variable {N n : ℕ}

private theorem w813733 {m : ℕ} (u v : Fin m → ℂ) : ‖u ⬝ᵥ v‖ ≤ m * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  calc ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = m * (‖u‖ * ‖v‖) := by simp

theorem w733425 (C : Pair N n) (T : ℝ) :
    ∃ r₀ > 0, ∀ (X : ℂ → v506607 N) c L, C.w362971 T X c L → ∀ z ∈ closedBall (0 : ℂ) 1, r₀ ≤ ‖X z‖ := by
  set T₁ : ℝ := max T 1 with hT₁
  have w756163 : 0 < T₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set e : v506607 N → v506607 C.P := fun y a => MvPolynomial.eval y (C.euler a) with he
  have w682459 : Continuous e := continuous_pi fun a => MvPolynomial.continuous_eval _
  have he0 : e 0 = 0 := by
    funext a
    show MvPolynomial.eval 0 (C.euler a) = 0
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact (C.degrees.2.2 a).coeff_eq_zero (by simp)
  set A : ℝ := (C.P : ℝ) * T₁ + 1 with hA
  have w671926 : 0 < A := by positivity
  obtain ⟨r₀, hr₀, hr⟩ := Metric.continuousAt_iff.1 (w682459.continuousAt (x := 0)) (1 / A) (by positivity)
  refine ⟨r₀, hr₀, fun X c L hX z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  have w134867 : ‖e (X z)‖ < 1 / A := by
    have := hr (x := X z) (by rw [dist_zero_right]; exact hlt)
    rwa [he0, dist_zero_right] at this
  have h1 := (hX.1 z hz).2 0 0
  simp only [ite_true] at h1
  have w573381 : C.v157218 (X z) (c z) 0 = e (X z) := by simp [Pair.v157218, he]
  rw [w573381] at h1
  have hL : ‖L z 0‖ ≤ T₁ := ((norm_le_pi_norm (L z) 0).trans (hX.2.2.2.2.1 z hz)).trans (le_max_left _ _)
  have h2 := w813733 (L z 0) (e (X z))
  rw [h1, norm_one] at h2
  have h3 : (C.P : ℝ) * (‖L z 0‖ * ‖e (X z)‖) ≤ C.P * (T₁ * (1 / A)) := by
    gcongr
  have h4 : (C.P : ℝ) * (T₁ * (1 / A)) < 1 := by
    have : (C.P : ℝ) * (T₁ * (1 / A)) = (C.P * T₁) / A := by ring
    rw [this, div_lt_one w671926, hA]; linarith
  linarith

theorem w528689 (w932139 : w915377) (C : Pair N n) (δ : ℝ) (φ : v506607 N → ℝ)
    (hφ : v935088 φ) (S : Set (ℂ × ℂ)) (Y : ℂ → ℂ → v506607 N) (c : ℂ → Fin n → v506607 C.R)
    (hY : ContinuousOn (fun p : ℂ × ℂ => Y p.1 p.2) S) (hc : ContinuousOn (fun p : ℂ × ℂ => c p.2) S)
    (hb : ∀ p ∈ S, C.v359387 (Y p.1 p.2) (c p.2)) :
    ContinuousOn (fun p : ℂ × ℂ => C.w102475 δ φ (Y p.1 p.2) (c p.2)) S := by
  have w107972 : Continuous (fun q : v506607 N × (Fin n → v506607 C.R) => C.v157218 q.1 q.2) := by
    refine continuous_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simp only [Pair.v157218, Fin.cons_zero]
      exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
    · show Continuous fun q : v506607 N × (Fin n → v506607 C.R) => v279246 C.value q.1 (q.2 j)
      unfold v279246
      refine continuous_pi fun l => continuous_finsetSum _ fun i _ => ?_
      have h := MvPolynomial.continuous_eval (C.value i l)
      fun_prop
  intro p hp
  obtain ⟨hy, hli⟩ := hb p hp
  have hy0 : Y p.1 p.2 ≠ 0 := hy.1
  have hg : v376252 (C.v157218 (Y p.1 p.2) (c p.2)) ≠ 0 := ((((w932139 C.P (n + 1)).1 _).2.1).2 hli).ne'
  have hn : w142498 (Y p.1 p.2) ≠ 0 := by
    intro h0
    apply hy0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i (Finset.mem_univ i)
    simpa using this
  have hφc : ContinuousAt φ (Y p.1 p.2) :=
    (hφ.1.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hy0)
  unfold Pair.w102475
  have w508384 : ContinuousOn (fun q : ℂ × ℂ => C.v157218 (Y q.1 q.2) (c q.2)) S :=
    w107972.comp_continuousOn (f := fun q : ℂ × ℂ => (Y q.1 q.2, c q.2)) (hY.prodMk hc)
  have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => v376252 (C.v157218 (Y q.1 q.2) (c q.2))) S p :=
    ((w013329.w135473 (N := C.P) (k := n + 1)).comp_continuousOn w508384) p hp
  have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => w142498 (Y q.1 q.2)) S p :=
    w013329.w086785.continuousAt.comp_continuousWithinAt (hY p hp)
  have h3 : ContinuousWithinAt (fun q : ℂ × ℂ => φ (Y q.1 q.2)) S p :=
    ContinuousAt.comp_continuousWithinAt (g := φ) (f := fun q : ℂ × ℂ => Y q.1 q.2) hφc (hY p hp)
  exact (((h1.log hg).const_mul _).sub ((h2.log hn).const_mul _)).add h3

theorem w728249 (w204204 : w527779) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (T : ℝ)
    (hφ : v935088 φ) (X : ℂ → v506607 N) c L (V : ℂ → v506607 N) (hX : C.w362971 T X c L) (hV : w646351 T V) :
    ContinuousOn (fun z => C.v489398 δ φ (X z) (V z)) (sphere 0 1) := by
  obtain ⟨⟨H, w069535, hH⟩, -⟩ := w204204 N n C δ φ hφ
  have w557215 : ∀ z ∈ sphere (0 : ℂ) 1, X z ∈ C.w715738 := fun z hz => (hX.1 z (sphere_subset_closedBall hz)).1
  have w327966 : ContinuousOn X (sphere 0 1) := hX.2.1.1.continuousOn.mono sphere_subset_closedBall
  have hVc : ContinuousOn V (sphere 0 1) := hV.1.continuousOn.mono sphere_subset_closedBall
  have w674471 : ContinuousOn (fun z => H (X z)) (sphere 0 1) := w069535.comp w327966 w557215
  have hq : ContinuousOn (fun z => w098123 (Matrix.of (H (X z))) (V z)) (sphere 0 1) :=
    w013329.w472738.comp_continuousOn (f := fun z => (H (X z), V z)) (w674471.prodMk hVc)
  refine hq.congr fun z hz => ?_
  exact (hH (X z) (w557215 z hz)).2 (V z)

theorem w492830 (w204204 : w527779) (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (ρ T : ℝ)
    (hφ : v935088 φ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ > 0, ∀ (X : ℂ → v506607 N) c L (V : ℂ → v506607 N) Y, C.w362971 T X c L → w646351 T V →
      C.w505523 ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₀, ∀ z ∈ sphere (0 : ℂ) 1,
        C.v489398 δ φ (Y t z) (deriv (fun t' => Y t' z) t) ≤ C.v489398 δ φ (X z) (V z) + η := by
  obtain ⟨⟨H, w069535, hH⟩, -⟩ := w204204 N n C δ φ hφ
  set T₁ : ℝ := max T 1 with hT₁
  have w343213 : 1 ≤ T₁ := le_max_right _ _
  have w756163 : 0 < T₁ := by linarith
  have w232907 : T ≤ T₁ := le_max_left _ _
  obtain ⟨r₀, w937546, hr₀⟩ := w733425 C.toPair T
  set c₀ : ℝ := min (r₀ / 2) T₁ with hc₀
  have w690171 : 0 < c₀ := lt_min (by positivity) w756163
  have w563920 : c₀ ≤ T₁ := min_le_right _ _
  set K : Set (v506607 N) := {y | (∀ j, MvPolynomial.eval y (C.eqn j) = 0) ∧ c₀ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * T₁} with hK
  have w500046 : K ⊆ C.w715738 := fun y hy => ⟨fun h0 => by
      have := hy.2.1; rw [h0, norm_zero] at this; linarith, hy.1⟩
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have w000213 : K = (⋂ j, {y : v506607 N | MvPolynomial.eval y (C.eqn j) = 0}) ∩
          ({y | c₀ ≤ ‖y‖} ∩ {y | ‖y‖ ≤ 2 * T₁}) := by
        ext y; simp [hK]
      rw [w000213]
      exact (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    · exact (Metric.isBounded_closedBall (x := (0 : v506607 N)) (r := 2 * T₁)).subset fun y hy => by
        simpa using hy.2.2
  set S := K ×ˢ closedBall (0 : v506607 N) (T₁ + 1) with hS
  have hSc : IsCompact S := hKc.prod (isCompact_closedBall _ _)
  have w568790 : ContinuousOn (fun p : v506607 N × v506607 N => w098123 (Matrix.of (H p.1)) p.2) S :=
    w013329.w472738.comp_continuousOn (f := fun p : v506607 N × v506607 N => (H p.1, p.2))
      (((w069535.mono w500046).comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  obtain ⟨δ₀, hδ₀, hU⟩ :=
    Metric.uniformContinuousOn_iff.1 (hSc.uniformContinuousOn_of_continuous w568790) η hη
  set K1 : ℝ := T₁ * (1 + ρ + ρ ^ 2) with w639299
  set K0 : ℝ := T₁ * (1 + ρ) with w492196
  have hK1 : 0 < K1 := by positivity
  have hK0 : 0 < K0 := by positivity
  set m : ℝ := min δ₀ (min c₀ 1) with w424745
  have hm : 0 < m := lt_min hδ₀ (lt_min w690171 one_pos)
  have w708879 : m ≤ δ₀ := min_le_left _ _
  have w171211 : m ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (ρ / 2) (m / (2 * (K1 + 4 * K0))), lt_min (by positivity) (by positivity), ?_⟩
  intro X c L V Y hX hV hY t ht z hz
  set s₀ := min (ρ / 2) (m / (2 * (K1 + 4 * K0))) with hs₀
  have w960578 : s₀ ≤ ρ / 2 := min_le_left _ _
  have w088018 : s₀ * (2 * (K1 + 4 * K0)) ≤ m := by
    have := min_le_right (ρ / 2) (m / (2 * (K1 + 4 * K0)))
    rwa [le_div_iff₀ (by positivity)] at this
  have w657051 : 0 < s₀ := lt_min (by positivity) (by positivity)
  have ht' : ‖t‖ < s₀ := by simpa using ht
  have w537519 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
  have w922698 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨w206874, W, R, hW, hR⟩ := hY
  have w861617 : ‖X z‖ ≤ T := hX.2.1.2.1 z w922698
  have w050157 : ‖V z‖ ≤ T := hV.2.1 z w922698
  have w937041 : ‖W z‖ ≤ T := hW.2.1 z w922698
  have w042304 : X z ∈ C.w715738 := (hX.1 z w922698).1
  have w851706 : Y t z ∈ C.w715738 := (w206874 t w537519 z w922698).2
  have w444338 : 2 * c₀ ≤ ‖X z‖ := by
    have := hr₀ X c L hX z w922698
    have : 2 * c₀ ≤ r₀ := by rw [hc₀]; linarith [min_le_left (r₀ / 2) T₁]
    linarith
  have w731111 : ∀ w ∈ ball (0 : ℂ) ρ, ‖Y w z - X z - w • V z‖ ≤ ‖w‖ ^ 2 * K0 := by
    intro w hw
    obtain ⟨w675626, w638798, -⟩ := hR w hw
    have w184270 : ‖R w z‖ ≤ T := w675626.2.1 z w922698
    have w409265 : ‖w‖ < ρ := by simpa using hw
    rw [w638798 z w922698]
    have heq : X z + w • V z + w ^ 2 • W z + w ^ 3 • R w z - X z - w • V z = w ^ 2 • W z + w ^ 3 • R w z := by
      abel
    rw [heq]
    calc ‖w ^ 2 • W z + w ^ 3 • R w z‖ ≤ ‖w‖ ^ 2 * T + ‖w‖ ^ 3 * T := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left w937041 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left w184270 (by positivity)
      _ ≤ ‖w‖ ^ 2 * K0 := by
          rw [w492196]
          have h0 : 0 ≤ ‖w‖ := norm_nonneg _
          have h3 : ‖w‖ ^ 3 * T ≤ ‖w‖ ^ 3 * T₁ := mul_le_mul_of_nonneg_left w232907 (by positivity)
          have h4 : ‖w‖ ^ 3 * T₁ ≤ ‖w‖ ^ 2 * (ρ * T₁) := by
            calc ‖w‖ ^ 3 * T₁ = ‖w‖ ^ 2 * (‖w‖ * T₁) := by ring
              _ ≤ ‖w‖ ^ 2 * (ρ * T₁) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w409265.le w756163.le) (by positivity)
          have h5 : ‖w‖ ^ 2 * T ≤ ‖w‖ ^ 2 * T₁ := mul_le_mul_of_nonneg_left w232907 (by positivity)
          nlinarith [pow_nonneg h0 2]
  have w110546 : ‖Y t z - X z‖ ≤ ‖t‖ * K1 := by
    have h1 := w731111 t w537519
    have h2 : ‖t • V z‖ ≤ ‖t‖ * T₁ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (w050157.trans w232907) (norm_nonneg _)
    have h3 : ‖Y t z - X z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * K0 := by
      have : Y t z - X z = (Y t z - X z - t • V z) + t • V z := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have w630317 : ‖t‖ ≤ ρ := by linarith
    refine h3.trans ?_
    rw [w639299, w492196]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left w630317 (by positivity : (0 : ℝ) ≤ ‖t‖ * T₁ * (1 + ρ))]
  have w948063 : ∀ w ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ (fun w => Y w z) w := fun w hw =>
    ((w206874 w hw z w922698).1.comp (f := fun w : ℂ => (w, z)) (analyticAt_id.prod analyticAt_const)).differentiableAt
  have hderiv : deriv (fun w => Y w z - X z - w • V z) t = deriv (fun w => Y w z) t - V z := by
    have := (((w948063 t w537519).hasDerivAt.sub_const (X z)).sub ((hasDerivAt_id t).smul_const (V z)))
    rw [one_smul] at this
    exact this.deriv
  have w469865 : ‖deriv (fun w => Y w z) t - V z‖ ≤ s₀ * (4 * K0) := by
    rw [← hderiv]
    have hdiff : DifferentiableOn ℂ (fun w => Y w z - X z - w • V z) (ball 0 ρ) := fun w hw =>
      (((w948063 w hw).sub_const (X z)).sub (differentiableAt_id.smul_const (V z))).differentiableWithinAt
    have hsub : closedBall t s₀ ⊆ ball (0 : ℂ) ρ := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_insert' w t
      linarith [norm_sub_norm_le w t]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le w657051 (hdiff.diffContOnCl_ball hsub)
      (C := (2 * s₀) ^ 2 * K0) (fun w hw => by
        have hwb := hsub (sphere_subset_closedBall hw)
        refine (w731111 w hwb).trans (mul_le_mul_of_nonneg_right ?_ hK0.le)
        rw [mem_sphere, dist_eq_norm] at hw
        have : ‖w‖ ≤ 2 * s₀ := by linarith [norm_le_insert' w t, norm_sub_norm_le w t]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2)
    refine hc.trans (le_of_eq ?_)
    field_simp
    ring
  have w331590 : s₀ * K1 ≤ m / 2 := by nlinarith
  have w976191 : s₀ * (4 * K0) ≤ m / 2 := by nlinarith
  have w411969 : ‖t‖ * K1 ≤ m / 2 := (mul_le_mul_of_nonneg_right ht'.le hK1.le).trans w331590
  have w632446 : (Y t z, deriv (fun w => Y w z) t) ∈ S := by
    refine ⟨⟨w851706.2, ?_, ?_⟩, ?_⟩
    · have := norm_sub_norm_le (X z) (Y t z)
      rw [norm_sub_rev] at this
      linarith
    · have := norm_le_insert' (Y t z) (X z)
      linarith
    · rw [mem_closedBall, dist_zero_right]
      have := norm_le_insert' (deriv (fun w => Y w z) t) (V z)
      linarith
  have w145499 : (X z, V z) ∈ S := by
    refine ⟨⟨w042304.2, ?_, ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [mem_closedBall, dist_zero_right]; linarith
  have hdist : dist (Y t z, deriv (fun w => Y w z) t) (X z, V z) < δ₀ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (by linarith) (by linarith)
  have hlt := hU _ w632446 _ w145499 hdist
  rw [Real.dist_eq] at hlt
  rw [(hH (Y t z) w851706).2, (hH (X z) w042304).2]
  linarith [le_abs_self (w098123 (Matrix.of (H (Y t z))) (deriv (fun w => Y w z) t) - w098123 (Matrix.of (H (X z))) (V z))]


end w439130.w772194.v795747.w438592.w465949.w126474
