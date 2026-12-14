import P.M61363

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194.w438592.w465949.w013329

theorem w214614 {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (V : v506607 k) (r : ℝ) :
    w098123 M (r • V) = r ^ 2 * w098123 M V := by
  unfold w098123
  have h1 : star (r • V) = r • star V := by
    ext i; simp [Pi.smul_apply]
  rw [h1]
  have h2 : M.mulVec (r • V) = r • M.mulVec V := by
    rw [← Complex.coe_smul, Matrix.mulVec_smul, Complex.coe_smul]
  rw [h2, smul_dotProduct, dotProduct_smul, smul_smul, Complex.smul_re]
  ring

theorem w925850 {k : ℕ} (V : v506607 k) (r : ℝ) : w142498 (r • V) = r ^ 2 * w142498 V := by
  unfold w142498
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

theorem w395269 {N : ℕ} (y V : v506607 N) (r : ℝ) : w189011 y (r • V) = r ^ 2 * w189011 y V := by
  unfold w189011
  rw [w925850, dotProduct_smul, norm_smul]
  simp [mul_pow]
  ring

theorem w235385 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) (r : ℝ) :
    w292380 f y (r • v) = r ^ 2 * w292380 f y v := by
  unfold w292380
  rw [smul_comm I r v]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem w569887 {N n : ℕ} (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (y V : v506607 N) (r : ℝ) :
    C.v489398 δ φ y (r • V) = r ^ 2 * C.v489398 δ φ y V := by
  unfold w109341.v489398
  rw [w214614, w395269, w235385]
  ring

theorem w086785 {k : ℕ} : Continuous (fun v : v506607 k => w142498 v) := by
  unfold w142498; fun_prop

theorem w135473 {N k : ℕ} : Continuous (fun B : Fin k → v506607 N => v376252 B) := by
  unfold v376252
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

theorem w528689 (w932139 : w915377) {N n : ℕ} (C : Cone N n) (δ : ℝ) (φ : v506607 N → ℝ)
    (hφ : v935088 φ) (S : Set (ℂ × ℂ)) (Y : ℂ → ℂ → v506607 N) (F : ℂ → ℂ → Fin (n + 1) → v506607 N)
    (hY : ContinuousOn (fun p : ℂ × ℂ => Y p.1 p.2) S) (hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) S)
    (hfr : ∀ p ∈ S, C.w012146 (Y p.1 p.2) (F p.1 p.2)) :
    ContinuousOn (fun p : ℂ × ℂ => w102475 δ φ (Y p.1 p.2) (F p.1 p.2)) S := by
  intro p hp
  obtain ⟨hy, -, hli⟩ := hfr p hp
  have hy0 : Y p.1 p.2 ≠ 0 := hy.1
  have hg : v376252 (F p.1 p.2) ≠ 0 := ((((w932139 N (n + 1)).1 (F p.1 p.2)).2.1).2 hli).ne'
  have hn : w142498 (Y p.1 p.2) ≠ 0 := by
    intro h0
    apply hy0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i (Finset.mem_univ i)
    simpa using this
  have hφc : ContinuousAt φ (Y p.1 p.2) :=
    (hφ.1.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hy0)
  unfold w102475
  have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => v376252 (F q.1 q.2)) S p :=
    w135473.continuousAt.comp_continuousWithinAt (hF p hp)
  have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => w142498 (Y q.1 q.2)) S p :=
    w086785.continuousAt.comp_continuousWithinAt (hY p hp)
  have h3 : ContinuousWithinAt (fun q : ℂ × ℂ => φ (Y q.1 q.2)) S p :=
    ContinuousAt.comp_continuousWithinAt (g := φ) (f := fun q : ℂ × ℂ => Y q.1 q.2) hφc (hY p hp)
  exact (((h1.log hg).const_mul _).sub ((h2.log hn).const_mul _)).add h3

theorem w472738 {N : ℕ} :
    Continuous (fun p : (Fin N → Fin N → ℂ) × v506607 N => w098123 (Matrix.of p.1) p.2) := by
  unfold w098123
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  fun_prop

theorem w728249 (w204204 : w527779) {N n : ℕ} (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (T : ℝ)
    (hφ : v935088 φ) (X : ℂ → v506607 N) B L (V : ℂ → v506607 N) (hX : C.w369756 T X B L) (hV : w646351 T V) :
    ContinuousOn (fun z => C.v489398 δ φ (X z) (V z)) (sphere 0 1) := by
  obtain ⟨⟨H, w069535, hH⟩, -⟩ := w204204 N n C δ φ hφ
  have w557215 : ∀ z ∈ sphere (0 : ℂ) 1, X z ∈ C.w715738 := fun z hz =>
    ((hX.1 z (sphere_subset_closedBall hz)).1).1
  have w327966 : ContinuousOn X (sphere 0 1) := hX.2.1.1.continuousOn.mono sphere_subset_closedBall
  have hVc : ContinuousOn V (sphere 0 1) := hV.1.continuousOn.mono sphere_subset_closedBall
  have w674471 : ContinuousOn (fun z => H (X z)) (sphere 0 1) := w069535.comp w327966 w557215
  have hq : ContinuousOn (fun z => w098123 (Matrix.of (H (X z))) (V z)) (sphere 0 1) :=
    w472738.comp_continuousOn (f := fun z => (H (X z), V z)) (w674471.prodMk hVc)
  refine hq.congr fun z hz => ?_
  exact ((hH (X z) (w557215 z hz)).2 (V z))

theorem w492830 (w204204 : w527779) {N n : ℕ} (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (ρ T : ℝ)
    (hφ : v935088 φ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ > 0, ∀ (X : ℂ → v506607 N) B L (V : ℂ → v506607 N) Y, C.w369756 T X B L → w646351 T V →
      C.w505523 ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₀, ∀ z ∈ sphere (0 : ℂ) 1,
        C.v489398 δ φ (Y t z) (deriv (fun t' => Y t' z) t) ≤ C.v489398 δ φ (X z) (V z) + η := by
  obtain ⟨⟨H, w069535, hH⟩, -⟩ := w204204 N n C δ φ hφ
  set T₁ : ℝ := max T 1 with hT₁
  have w343213 : 1 ≤ T₁ := le_max_right _ _
  have w756163 : 0 < T₁ := by linarith
  have w232907 : T ≤ T₁ := le_max_left _ _
  set c₀ : ℝ := 1 / (2 * ((N : ℝ) + 1) * T₁) with hc₀
  have w128625 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have w690171 : 0 < c₀ := by positivity
  have w374119 : 2 * c₀ = 1 / (((N : ℝ) + 1) * T₁) := by rw [hc₀]; field_simp
  have w563920 : c₀ ≤ T₁ := by
    have h1 : 1 / (((N : ℝ) + 1) * T₁) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
      nlinarith
    linarith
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
    w472738.comp_continuousOn (f := fun p : v506607 N × v506607 N => (H p.1, p.2))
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
  intro X B L V Y hX hV hY t ht z hz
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
  have w042304 : X z ∈ C.w715738 := (hX.1 z w922698).1.1
  have w851706 : Y t z ∈ C.w715738 := (w206874 t w537519 z w922698).2
  have w444338 : 2 * c₀ ≤ ‖X z‖ := by
    have h1 := (hX.1 z w922698).2 0 0
    simp only [ite_true, Fin.cons_zero] at h1
    have hL : ‖L z‖ ≤ T := hX.2.2.2.2.1 z w922698
    have hle : (1 : ℝ) ≤ N * (T₁ * ‖X z‖) := by
      have h2 : ‖L z 0 ⬝ᵥ X z‖ ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
        unfold dotProduct
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
      rw [h1, norm_one] at h2
      refine h2.trans ?_
      calc ∑ i, ‖L z 0 i‖ * ‖X z i‖ ≤ ∑ _i : Fin N, T₁ * ‖X z‖ := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ (norm_le_pi_norm _ i) (norm_nonneg _) w756163.le
            exact ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans (hL.trans w232907)
        _ = N * (T₁ * ‖X z‖) := by simp
    rw [w374119, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (X z)]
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

end w439130.w772194.w438592.w465949.w013329
