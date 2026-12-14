import Mathlib

open Metric Set Filter Topology Complex Real

namespace w439130.w772194.w438592.w813177.w980344


private lemma w090607 {k : ℕ} {x : Fin k → ℂ} {ρ C : ℝ} (hρ : 0 < ρ) (n : ℕ)
    (h : ∑ i, ‖x i‖ ^ 2 * ρ ^ (2 * n) ≤ C) : ‖x‖ ≤ √C * ρ⁻¹ ^ n := by
  have w974173 : 0 < ρ ^ n := pow_pos hρ n
  have hC : 0 ≤ √C * ρ⁻¹ ^ n := by positivity
  refine (pi_norm_le_iff_of_nonneg hC).2 fun i => ?_
  have hi : ‖x i‖ ^ 2 * ρ ^ (2 * n) ≤ C :=
    le_trans (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2 * ρ ^ (2 * n))
      (fun _ _ => by positivity) (Finset.mem_univ i)) h
  have h2 : ‖x i‖ * ρ ^ n ≤ √C := by
    apply Real.le_sqrt_of_sq_le
    calc (‖x i‖ * ρ ^ n) ^ 2 = ‖x i‖ ^ 2 * ρ ^ (2 * n) := by ring
      _ ≤ C := hi
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ w974173]
  exact h2

private lemma w326948 {k : ℕ} {b : ℕ → Fin k → ℂ} {a : ℕ → Fin k → ℂ} {β : ℕ → ℝ}
    {σ : ℝ} (hσ : 0 ≤ σ) (N : ℕ) (w055743 : ∀ n, N < n → b n = 0) (hb : ∀ n, ‖b n‖ ≤ β n)
    (ha : ∀ n, ‖a n‖ ≤ β n) (hs : Summable fun n => σ ^ n * (2 * β n)) {z : ℂ} (hz : ‖z‖ ≤ σ) :
    ‖∑ n ∈ Finset.range (N + 1), z ^ n • b n - ∑' n, z ^ n • a n‖ ≤
      ∑' n, σ ^ n * ‖b n - a n‖ := by
  have hle : ∀ n, ‖z ^ n • (b n - a n)‖ ≤ σ ^ n * ‖b n - a n‖ := fun n => by
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _)
  have hdom : ∀ n, σ ^ n * ‖b n - a n‖ ≤ σ ^ n * (2 * β n) := fun n =>
    mul_le_mul_of_nonneg_left (by
      calc ‖b n - a n‖ ≤ ‖b n‖ + ‖a n‖ := norm_sub_le _ _
        _ ≤ 2 * β n := by linarith [hb n, ha n]) (pow_nonneg hσ n)
  have hs1 : Summable fun n => σ ^ n * ‖b n - a n‖ :=
    Summable.of_nonneg_of_le (fun n => by positivity) hdom hs
  have w344415 : Summable fun n => ‖z ^ n • (b n - a n)‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hs1
  have hsa : Summable fun n => z ^ n • a n := by
    refine Summable.of_norm_bounded (g := fun n => σ ^ n * (2 * β n)) hs fun n => ?_
    rw [norm_smul, norm_pow]
    have hβ : 0 ≤ β n := (norm_nonneg _).trans (ha n)
    calc ‖z‖ ^ n * ‖a n‖ ≤ σ ^ n * β n :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n) (ha n) (norm_nonneg _)
            (pow_nonneg hσ n)
      _ ≤ σ ^ n * (2 * β n) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hσ n)
  have hfin : ∑ n ∈ Finset.range (N + 1), z ^ n • b n = ∑' n, z ^ n • b n := by
    rw [tsum_eq_sum]
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [w055743 n (by omega), smul_zero]
  have w718680 : Summable fun n => z ^ n • b n := by
    refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [w055743 n (by omega), smul_zero]
  rw [hfin, ← w718680.tsum_sub hsa]
  simp_rw [← smul_sub]
  exact (norm_tsum_le_tsum_norm w344415).trans (w344415.tsum_le_tsum hle hs1)

private lemma w044257 (r R : ℝ) : IsOpen {z : ℂ | max r 0 < ‖z‖ ∧ ‖z‖ < R} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma w949560 {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {p : ℂ → Fin k → ℂ}
    {U : Set ℂ} (hG : DifferentiableOn ℂ G U) (hp : DifferentiableOn ℂ p U) (c : ℂ) :
    DifferentiableOn ℂ (fun z => fun i => c * ∑ j, G z i j * p z j) U := by
  refine differentiableOn_pi.2 fun i => ?_
  refine DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun j _ => ?_) c
  exact (differentiableOn_pi.1 (differentiableOn_pi.1 hG i) j).mul (differentiableOn_pi.1 hp j)

private lemma w704307 {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {p : ℂ → Fin k → ℂ}
    {r R : ℝ} (hG : DifferentiableOn ℂ G {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (hp : DifferentiableOn ℂ p {z : ℂ | max r 0 < ‖z‖ ∧ ‖z‖ < R}) (c : ℂ) (m : ℕ) :
    DifferentiableOn ℂ (fun z => (z ^ (m + 1))⁻¹ • fun i => c * ∑ j, G z i j * p z j)
      {z : ℂ | max r 0 < ‖z‖ ∧ ‖z‖ < R} := by
  have hsub : {z : ℂ | max r 0 < ‖z‖ ∧ ‖z‖ < R} ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
    fun z hz => ⟨(le_max_left r 0).trans_lt hz.1, hz.2⟩
  refine DifferentiableOn.smul (𝕜' := ℂ) ?_ (w949560 (hG.mono hsub) hp c)
  refine ((differentiable_pow (m + 1)).differentiableOn).inv fun z hz => ?_
  exact pow_ne_zero _ (norm_pos_iff.1 ((le_max_right r 0).trans_lt hz.1))

private lemma w811792 {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {p : ℂ → Fin k → ℂ}
    {r R ρ : ℝ} (hr : r < 1) (w519035 : 1 ≤ ρ) (w887066 : ρ < R)
    (hG : DifferentiableOn ℂ G {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (hp : DifferentiableOn ℂ p {z : ℂ | max r 0 < ‖z‖ ∧ ‖z‖ < R}) (c : ℂ) (m : ℕ) :
    (∮ z in C(0, ρ), (z ^ (m + 1))⁻¹ • fun i => c * ∑ j, G z i j * p z j) =
      ∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • fun i => c * ∑ j, G z i j * p z j := by
  have hF := w704307 hG hp c m
  have hmax : max r 0 < 1 := max_lt hr one_pos
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable one_pos w519035
    countable_empty (hF.continuousOn.mono fun z hz => ?_) fun z hz => ?_
  · rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
    exact ⟨hmax.trans_le hz.2, hz.1.trans_lt w887066⟩
  · rw [sdiff_empty, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hz
    exact hF.differentiableAt ((w044257 r R).mem_nhds ⟨hmax.trans hz.2, hz.1.trans w887066⟩)

private lemma w574664 {k : ℕ} (m : ℕ) (e : Fin k → ℂ) :
    (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • e) = if m = 0 then (2 * π * I) • e else 0 := by
  rw [circleIntegral.integral_smul_const]
  rcases m with _ | m
  · have h := circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := 0) (R := 1)
      (by simp)
    simp only [sub_zero] at h
    simp [h]
  · have h := circleIntegral.integral_sub_zpow_of_ne (n := -((m + 2 : ℕ) : ℤ)) (by omega) 0 0 1
    simp only [sub_zero, zpow_neg, zpow_natCast] at h
    simp [h]

private lemma w884117 {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {p : ℂ → Fin k → ℂ}
    {S : Set ℂ} (hG : ContinuousOn G S) (hp : ContinuousOn p S) (h0 : (0 : ℂ) ∉ S) (c : ℂ)
    (m : ℕ) : ContinuousOn (fun z => (z ^ (m + 1))⁻¹ • fun i => c * ∑ j, G z i j * p z j) S := by
  refine ContinuousOn.smul ((continuous_pow (m + 1)).continuousOn.inv₀ fun z hz => ?_) ?_
  · exact pow_ne_zero _ fun h => h0 (h ▸ hz)
  refine continuousOn_pi.2 fun i => ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact (continuousOn_pi.1 (continuousOn_pi.1 hG i) j).mul (continuousOn_pi.1 hp j)

private lemma w136970 {k : ℕ} {A : Fin k → Fin k → ℂ} {M : ℝ} (hA : ‖A‖ ≤ M) (c : ℂ)
    (w : Fin k → ℂ) : ‖fun i => c * ∑ j, A i j * w j‖ ≤ ‖c‖ * (k * M) * ‖w‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  calc ‖∑ j, A i j * w j‖ ≤ ∑ j, ‖A i j * w j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin k, M * ‖w‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)).trans hA)
          (norm_le_pi_norm w j) (norm_nonneg _) hM
    _ = k * M * ‖w‖ := by simp [mul_assoc]

private lemma w711905 {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {P : ℕ → ℂ → Fin k → ℂ}
    {v : ℂ → Fin k → ℂ} {δ : ℕ → ℝ} (hG : ContinuousOn G (sphere 0 1))
    (hP : ∀ j, ContinuousOn (P j) (sphere 0 1)) (w573381 : ContinuousOn v (sphere 0 1))
    (hδ : Tendsto δ atTop (𝓝 0)) (w403388 : ∀ j, ∀ z ∈ sphere (0 : ℂ) 1, ‖P j z - v z‖ ≤ δ j)
    (c : ℂ) (m : ℕ) :
    Tendsto (fun j => ∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • fun i => c * ∑ l, G z i l * P j z l)
      atTop (𝓝 (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • fun i => c * ∑ l, G z i l * v z l)) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hG
  have h0 : (0 : ℂ) ∉ sphere (0 : ℂ) 1 := by simp
  have hF := w884117 hG w573381 h0 c m
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
    (by simpa using (hδ.const_mul (‖c‖ * (k * M))).const_mul (2 * π * 1))
  have w504469 := w884117 hG (hP j) h0 c m
  have hsub := circleIntegral.integral_sub (w504469.circleIntegrable zero_le_one)
    (hF.circleIntegrable zero_le_one)
  rw [← hsub]
  refine (circleIntegral.norm_integral_le_of_norm_le_const (E := Fin k → ℂ)
    (C := ‖c‖ * (k * M) * δ j) zero_le_one fun z hz => ?_).trans (le_of_eq (by ring))
  have w922698 : ‖z‖ = 1 := by simpa using hz
  rw [← smul_sub, norm_smul, norm_inv, norm_pow, w922698, one_pow, inv_one, one_mul]
  have heq : ((fun i => c * ∑ l, G z i l * P j z l) - fun i => c * ∑ l, G z i l * v z l) =
      fun i => c * ∑ l, G z i l * (P j z - v z) l := by
    ext i
    simp [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  refine (w136970 (hM z hz) c _).trans ?_
  have w646646 : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
  exact mul_le_mul_of_nonneg_left (w403388 j z hz) (by positivity)

theorem v607141 {k : ℕ} {G : ℂ → Fin k → Fin k → ℂ} {r R c ρ C : ℝ} (hr : r < 1) (w519035 : 1 < ρ)
    (w887066 : ρ < R) (hG : DifferentiableOn ℂ G {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}) (e : Fin k → ℂ)
    (a : ℕ → ℕ → Fin k → ℂ)
    (hbound : ∀ N, ∑ n ∈ Finset.range (N + 1), ∑ i, ‖a N n i‖ ^ 2 * ρ ^ (2 * n) ≤ C)
    (heq : ∀ N, ∀ m ≤ N, (∮ z in C(0, ρ), (z ^ (m + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ j, G z i j * ∑ n ∈ Finset.range (N + 1), z ^ n * a N n j)) =
          if m = 0 then (2 * π * I) • e else 0) :
    ∃ R₁ : ℝ, 1 < R₁ ∧ ∃ v : ℂ → Fin k → ℂ, DifferentiableOn ℂ v (ball 0 R₁) ∧
      ∀ m : ℕ, (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • (fun i => (c : ℂ) * ∑ j, G z i j * v z j - e i)) = 0 := by
  classical
  have w401770 : 0 < ρ := by linarith
  set C' := max C 0 with hC'
  set β : ℕ → ℝ := fun n => √C' * ρ⁻¹ ^ n with hβ
  set b : ℕ → ℕ → Fin k → ℂ := fun N n => if n ≤ N then a N n else 0 with w860044
  have w055743 : ∀ N n, N < n → b N n = 0 := fun N n h => by simp [b, not_le.2 h]
  have hb : ∀ N n, ‖b N n‖ ≤ β n := by
    intro N n
    by_cases hn : n ≤ N
    · simp only [b, hn, ↓reduceIte]
      refine w090607 w401770 n (le_trans ?_ ((hbound N).trans (le_max_left C 0)))
      exact Finset.single_le_sum (f := fun n => ∑ i, ‖a N n i‖ ^ 2 * ρ ^ (2 * n))
        (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
    · simp only [b, hn, ↓reduceIte, norm_zero, β]
      positivity
  set K : Set (ℕ → Fin k → ℂ) := Set.pi univ fun n => closedBall 0 (β n) with w423438
  have hK : IsCompact K := isCompact_univ_pi fun n => isCompact_closedBall _ _
  have hmem : ∀ N, b N ∈ K := fun N n _ => mem_closedBall_zero_iff.2 (hb N n)
  obtain ⟨a₀, haK, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have ha : ∀ n, ‖a₀ n‖ ≤ β n := fun n => mem_closedBall_zero_iff.1 (haK n (mem_univ n))
  have w639332 : ∀ n, Tendsto (fun j => b (φ j) n) atTop (𝓝 (a₀ n)) :=
    fun n => tendsto_pi_nhds.1 hlim n
  set σ := (1 + ρ) / 2 with w978826
  have hσ1 : 1 < σ := by rw [w978826]; linarith
  have w322423 : σ < ρ := by rw [w978826]; linarith
  have w732630 : 0 ≤ σ := by linarith
  have hs : Summable fun n => σ ^ n * (2 * β n) := by
    have hq : σ * ρ⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one w401770]; exact w322423
    have h := (summable_geometric_of_lt_one (by positivity) hq).mul_left (2 * √C')
    refine h.congr fun n => ?_
    simp only [β, mul_pow]
    ring
  set P : ℕ → ℂ → Fin k → ℂ := fun N z => ∑ n ∈ Finset.range (N + 1), z ^ n • b N n with w799076
  set v : ℂ → Fin k → ℂ := fun z => ∑' n, z ^ n • a₀ n with w826706
  set δ : ℕ → ℝ := fun N => ∑' n, σ ^ n * ‖b N n - a₀ n‖ with w930953
  have w403388 : ∀ N z, ‖z‖ ≤ σ → ‖P N z - v z‖ ≤ δ N :=
    fun N z hz => w326948 w732630 N (w055743 N) (hb N) ha hs hz
  have hδ : Tendsto (fun j => δ (φ j)) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun j n => σ ^ n * ‖b (φ j) n - a₀ n‖) (g := fun _ => (0 : ℝ)) hs
      (fun n => by
        have h1 : Tendsto (fun j => ‖b (φ j) n - a₀ n‖) atTop (𝓝 0) := by
          simpa using ((w639332 n).sub_const (a₀ n)).norm
        simpa using h1.const_mul (σ ^ n))
      (Eventually.of_forall fun j n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (by linarith [hb (φ j) n, ha n])) (pow_nonneg w732630 n))
    simpa using h
  have w513159 : ∀ N, Differentiable ℂ (P N) := fun N =>
    Differentiable.fun_sum fun n _ => (differentiable_pow n).smul_const (b N n)
  have hunif : TendstoUniformlyOn (fun j => P (φ j)) v atTop (ball 0 σ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hδ.eventually (gt_mem_nhds hε)] with j hj z hz
    rw [dist_comm, dist_eq_norm]
    exact (w403388 _ z (mem_ball_zero_iff.1 hz).le).trans_lt hj
  have w573381 : DifferentiableOn ℂ v (ball 0 σ) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun j => (w513159 _).differentiableOn) isOpen_ball
  refine ⟨σ, hσ1, v, w573381, fun m => ?_⟩
  have hPa : ∀ N z j, P N z j = ∑ n ∈ Finset.range (N + 1), z ^ n * a N n j := by
    intro N z j
    simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [b, Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)]
  have w724196 : ∀ N, m ≤ N → (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ •
      fun i => (c : ℂ) * ∑ j, G z i j * P N z j) = if m = 0 then (2 * π * I) • e else 0 := by
    intro N hN
    rw [← w811792 hr w519035.le w887066 hG (w513159 N).differentiableOn (c : ℂ) m,
      ← heq N m hN]
    simp only [hPa]
  have w825584 : sphere (0 : ℂ) 1 ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by linarith, by linarith⟩
  have w265214 : sphere (0 : ℂ) 1 ⊆ ball 0 σ := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff]
    linarith
  have w568790 : ContinuousOn G (sphere 0 1) := hG.continuousOn.mono w825584
  have hvc : ContinuousOn v (sphere 0 1) := w573381.continuousOn.mono w265214
  have w661788 := w711905 (P := fun j => P (φ j)) (v := v)
    (δ := fun j => δ (φ j)) w568790 (fun j => (w513159 _).continuous.continuousOn) hvc hδ
    (fun j z hz => w403388 _ z (by rw [mem_sphere_zero_iff_norm] at hz; linarith)) (c : ℂ) m
  have hF : (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ • fun i => (c : ℂ) * ∑ l, G z i l * v z l) =
      if m = 0 then (2 * π * I) • e else 0 := by
    refine tendsto_nhds_unique w661788 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop m] with j hj
    exact (w724196 (φ j) (hj.trans (hφ.id_le j))).symm
  have h0 : (0 : ℂ) ∉ sphere (0 : ℂ) 1 := by simp
  have hi1 := (w884117 w568790 hvc h0 (c : ℂ) m).circleIntegrable zero_le_one
  have hinv : ContinuousOn (fun z : ℂ => (z ^ (m + 1))⁻¹) (sphere 0 1) :=
    (continuous_pow (m + 1)).continuousOn.inv₀ fun z hz =>
      pow_ne_zero _ (ne_of_mem_sphere hz one_ne_zero)
  have w264240 : CircleIntegrable (fun z : ℂ => (z ^ (m + 1))⁻¹ • e) 0 1 :=
    (hinv.smul (continuousOn_const (c := e))).circleIntegrable zero_le_one
  have hsplit : (fun z : ℂ => (z ^ (m + 1))⁻¹ • fun i => (c : ℂ) * ∑ j, G z i j * v z j - e i) =
      fun z => ((z ^ (m + 1))⁻¹ • fun i => (c : ℂ) * ∑ j, G z i j * v z j) -
        (z ^ (m + 1))⁻¹ • e := funext fun z => by rw [← smul_sub]; rfl
  rw [hsplit, circleIntegral.integral_sub hi1 w264240, hF, w574664]
  exact sub_self _

end w439130.w772194.w438592.w813177.w980344
