import P.M40020

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w439130.w705092.Order
open w772194 (v506607 w142498)

private lemma w347284 {m : ℕ} {Y : ℂ → v506607 (m + 2)} (w926604 : ∀ i, MeromorphicAt (fun s => Y s i) 0)
    (hinj : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) :
    ∃ (n : ℤ) (V : ℂ → v506607 (m + 2)) (w : v506607 (m + 2)), (∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) ∧
      Tendsto V (𝓝[≠] 0) (𝓝 w) ∧ ∃ i j, w i ≠ w j := by
  have hfin : ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 ≠ ⊤ := by
    intro i hi htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨s, hs, hs0⟩ := (htop.and hinj).exists
    exact hi (hs0.1 (hs.trans hs0.2.symm))
  obtain ⟨ord, w030996⟩ : ∃ ord : Fin (m + 2) → ℤ,
      ∀ i, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = ord i := by
    have hex : ∀ i, ∃ k : ℤ, i ≠ 0 → meromorphicOrderAt (fun s => Y s i) 0 = k := by
      intro i
      by_cases hi : i = 0
      · exact ⟨0, fun h => (h hi).elim⟩
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hfin i hi)
        exact ⟨k, fun _ => hk.symm⟩
    choose ord w472461 using hex
    exact ⟨ord, w472461⟩
  have w713276 : (Finset.univ.erase (0 : Fin (m + 2))).Nonempty := ⟨1, by simp⟩
  obtain ⟨j₀, w095346, w213328⟩ := Finset.exists_mem_eq_inf' w713276 ord
  have w159613 : ∀ i, i ≠ 0 → ord j₀ ≤ ord i := fun i hi =>
    w213328 ▸ Finset.inf'_le _ (by simp [hi])
  have w742138 : j₀ ≠ 0 := (Finset.mem_erase.mp w095346).1
  have hlim : ∀ i, ∃ wi : ℂ, Tendsto (fun s => s ^ (-ord j₀) * Y s i) (𝓝[≠] 0) (𝓝 wi) ∧
      (i = 0 → wi = 0) ∧ (i = j₀ → wi ≠ 0) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      refine ⟨0, ?_, fun _ => rfl, fun h => (w742138 h.symm).elim⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [hinj] with s hs
      simp [hs.2]
    · obtain ⟨g, hg, hg0, w566702⟩ := (meromorphicOrderAt_eq_int_iff (w926604 i)).mp (w030996 i hi)
      have hk : 0 ≤ ord i - ord j₀ := sub_nonneg.mpr (w159613 i hi)
      refine ⟨(0 : ℂ) ^ (ord i - ord j₀).toNat * g 0, ?_, fun h => (hi h).elim, fun h => ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s ^ (ord i - ord j₀).toNat * g s) 0 :=
          (continuousAt_id.pow _).mul hg.continuousAt
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [w566702, self_mem_nhdsWithin] with s hs hs0
        have w936455 : s ≠ 0 := by simpa using hs0
        rw [hs, sub_zero, smul_eq_mul, ← mul_assoc, ← zpow_add₀ w936455, ← zpow_natCast,
          Int.toNat_of_nonneg hk, show -ord j₀ + ord i = ord i - ord j₀ by ring]
      · subst h
        simp [hg0]
  choose w hw using hlim
  refine ⟨ord j₀, fun s i => s ^ (-ord j₀) * Y s i, w, fun s hs i => ?_,
    tendsto_pi_nhds.mpr fun i => (hw i).1, j₀, 0, ?_⟩
  · show Y s i = s ^ ord j₀ * (s ^ (-ord j₀) * Y s i)
    rw [← mul_assoc, ← zpow_add₀ hs, add_neg_cancel, zpow_zero, one_mul]
  · rw [(hw 0).2.1 rfl]
    exact (hw j₀).2.2 rfl

private lemma w768873 {m : ℕ} {Y V : ℂ → v506607 m} {w : v506607 m} {n : ℤ} {a : ℝ}
    (w245214 : ∀ s ≠ 0, ∀ i, Y s i = s ^ n * V s i) (hV : Tendsto V (𝓝[≠] 0) (𝓝 w)) (hw : w ≠ 0)
    (h : w253765 Y (fun y => Real.log (w142498 y)) a) : a = n := by
  obtain ⟨c, hc⟩ := h
  have hcont : Continuous (fun v : v506607 m => w142498 v) := by
    unfold w142498
    fun_prop
  have hpos : 0 < w142498 w := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hi' : w i ≠ 0 := hi
    unfold w142498
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  have hN : Tendsto (fun s => w142498 (V s)) (𝓝[≠] 0) (𝓝 (w142498 w)) := (hcont.tendsto w).comp hV
  have w463900 : Tendsto (fun s => Real.log (w142498 (V s))) (𝓝[≠] 0) (𝓝 (Real.log (w142498 w))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hN
  have hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < w142498 (V s) ∧
      |Real.log (w142498 (V s))| ≤ |Real.log (w142498 w)| + 1 := by
    refine (hN.eventually (lt_mem_nhds hpos)).and ?_
    filter_upwards [w463900.eventually (Metric.closedBall_mem_nhds _ one_pos)] with s hs
    rw [Real.dist_eq] at hs
    linarith [abs_sub_abs_le_abs_sub (Real.log (w142498 (V s))) (Real.log (w142498 w))]
  have w759487 : ∀ s ≠ (0 : ℂ), 0 < w142498 (V s) → Real.log (w142498 (Y s)) - a * Real.log (‖s‖ ^ 2) =
      2 * (n - a) * Real.log ‖s‖ + Real.log (w142498 (V s)) := by
    intro s hs hVs
    have w654061 : w142498 (Y s) = (‖s‖ ^ n) ^ 2 * w142498 (V s) := by
      unfold w142498
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [w245214 s hs i, norm_mul, norm_zpow, mul_pow]
    have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs
    rw [w654061, Real.log_mul (by positivity) hVs.ne']
    simp only [Real.log_pow, Real.log_zpow]
    push_cast
    ring
  have hbot : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  by_contra w713276
  have hna : 0 < |(n : ℝ) - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm w713276))
  have hlt : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      Real.log ‖s‖ < -((c + |Real.log (w142498 w)| + 1) / (2 * |(n : ℝ) - a|)) - 1 :=
    hbot.eventually (eventually_lt_atBot _)
  obtain ⟨s, hs0, ⟨w661260, hVK⟩, hcs, hls⟩ := (eventually_mem_nhdsWithin.and (hK.and (hc.and hlt))).exists
  have w936455 : s ≠ 0 := hs0
  have hcs' : |Real.log (w142498 (Y s)) - a * Real.log (‖s‖ ^ 2)| ≤ c := hcs
  rw [w759487 s w936455 w661260] at hcs'
  have h1 : |2 * ((n : ℝ) - a) * Real.log ‖s‖| ≤ c + |Real.log (w142498 w)| + 1 := by
    obtain ⟨h1, h2⟩ := abs_le.mp hcs'
    obtain ⟨h3, h4⟩ := abs_le.mp hVK
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_mul, abs_two] at h1
  have h2 : |Real.log ‖s‖| ≤ (c + |Real.log (w142498 w)| + 1) / (2 * |(n : ℝ) - a|) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith [neg_abs_le (Real.log ‖s‖)]

private lemma w907295 {m : ℕ} {w : v506607 m} (hw : ∃ i j, w i ≠ w j) :
    ∃ (S : Finset (Fin m)) (φ : ℝ), S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ᶠ v in 𝓝 w, v405171 S v φ := by
  obtain ⟨i, j, hij⟩ := hw
  set φ := Complex.arg (w j - w i)
  set h : Fin m → ℝ := fun k => (Complex.exp (-φ * Complex.I) * w k).re
  have w713276 : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ _⟩
  set μ := Finset.univ.inf' w713276 h
  have hμ : ∀ k, μ ≤ h k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  have hji : h i < h j := by
    have hz : Complex.exp (-φ * Complex.I) * (w j - w i) = (‖w j - w i‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (w j - w i)]
      rw [mul_left_comm, ← Complex.exp_add]
      simp [φ]
    have w795422 := congrArg Complex.re hz
    simp only [mul_sub, Complex.sub_re, Complex.ofReal_re] at w795422
    have : 0 < ‖w j - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hij))
    simp only [h]
    linarith
  refine ⟨Finset.univ.filter fun k => h k = μ, φ, ?_, ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' w713276 h
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm⟩⟩
  · intro hS
    have hj : j ∈ Finset.univ.filter fun k => h k = μ := by
      rw [hS]
      exact Finset.mem_univ j
    have w475282 : h j = μ := (Finset.mem_filter.mp hj).2
    linarith [hμ i]
  · have w264725 : ∀ k l, ∀ᶠ v in 𝓝 w, k ∈ Finset.univ.filter (fun k => h k = μ) →
        l ∉ Finset.univ.filter (fun k => h k = μ) → 0 < (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
      intro k l
      by_cases hk : k ∈ Finset.univ.filter (fun k => h k = μ)
      · by_cases hl : l ∈ Finset.univ.filter (fun k => h k = μ)
        · exact Eventually.of_forall fun _ _ hl' => absurd hl hl'
        · have w062121 : h k = μ := (Finset.mem_filter.mp hk).2
          have w573652 : h l ≠ μ := fun e => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)
          have hpos : 0 < (Complex.exp (-φ * Complex.I) * (w l - w k)).re := by
            have := lt_of_le_of_ne (hμ l) (Ne.symm w573652)
            simp only [h] at w062121 this
            rw [mul_sub, Complex.sub_re]
            linarith
          have hcont : Continuous fun v : v506607 m => (Complex.exp (-φ * Complex.I) * (v l - v k)).re := by
            fun_prop
          exact (hcont.tendsto w |>.eventually_const_lt hpos).mono fun v w573381 _ _ => w573381
      · exact Eventually.of_forall fun _ hk' => absurd hk' hk
    filter_upwards [eventually_all.mpr fun k => eventually_all.mpr (w264725 k)] with v w573381
    exact fun k hk l hl => w573381 k l hk hl

private lemma w670817 {m : ℕ} {S : Finset (Fin m)} {v : v506607 m} {φ r θ : ℝ} (n : ℤ) (hr : 0 < r)
    (h : v405171 S v φ) : v405171 S (fun i => circleMap 0 r θ ^ n * v i) (φ + n * θ) := by
  intro i hi j hj
  have he : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) ^ n =
      Complex.exp (-φ * Complex.I) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key : Complex.exp (-((φ + n * θ : ℝ) : ℂ) * Complex.I) *
      (circleMap 0 r θ ^ n * v j - circleMap 0 r θ ^ n * v i) =
      ((r ^ n : ℝ) : ℂ) * (Complex.exp (-φ * Complex.I) * (v j - v i)) := by
    rw [← he, circleMap, zero_add, mul_zpow, Complex.ofReal_zpow]
    ring
  rw [key, Complex.re_ofReal_mul]
  exact mul_pos (zpow_pos hr n) (h i hi j hj)

private lemma w760055 {E T : Type} (c : T → T → ℝ) (b : E × ℝ → T)
    (h : ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1) (e : E) (φ : ℝ) (t : T) (n : ℤ) :
    c t (b (e, φ + 2 * Real.pi * n)) = c t (b (e, φ)) + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := h e (φ + 2 * Real.pi * k) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * ((k : ℝ) + 1) = φ + 2 * Real.pi * k + 2 * Real.pi by ring, h1, ih]
    ring
  | pred k ih =>
    have h1 := h e (φ + 2 * Real.pi * (-(k : ℝ) - 1)) t
    push_cast at ih ⊢
    rw [show φ + 2 * Real.pi * (-(k : ℝ) - 1) + 2 * Real.pi = φ + 2 * Real.pi * -(k : ℝ) by ring, ih] at h1
    linarith

private lemma w517043 {X T : Type} [TopologicalSpace X] (b : X → T) (p : ℝ → X) {l : ℝ} (hl : 0 ≤ l)
    (hp : ContinuousOn p (Icc 0 l)) (h : ∀ θ ∈ Icc 0 l, ∀ᶠ x in 𝓝 (p θ), b x = b (p θ)) : b (p l) = b (p 0) := by
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have hc : ContinuousOn (b ∘ p) (Icc 0 l) := fun θ hθ => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact (hp θ hθ).tendsto.eventually (h θ hθ)
  exact isPreconnected_Icc.constant hc ⟨hl, le_rfl⟩ ⟨le_rfl, hl⟩

theorem w085558 : w497528 := by
  intro d A Y a w926604 hinj w472461
  obtain ⟨n, V, w, w245214, hV, i₀, j₀, hij⟩ := w347284 w926604 hinj
  have hw0 : w ≠ 0 := fun h => hij (by simp [h])
  have ha : a = n := w768873 w245214 hV hw0 w472461
  obtain ⟨S, φ, hS, w240064, w143018⟩ := w907295 ⟨i₀, j₀, hij⟩
  obtain ⟨b, w392235, w841441, w037828⟩ := A.fix S hS w240064
  have w000881 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ v405171 S (V s) φ :=
    (hinj.mono fun s h => h.1).and (hV.eventually w143018)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp w000881)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr γ hγ w104840 g hg
  have w167635 : ∀ θ ∈ Icc 0 (2 * Real.pi), Function.Injective (A.q (γ θ)) ∧
      v405171 S (A.q (γ θ)) (φ + n * θ) := by
    intro θ hθ
    have hs0 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.1.ne'
    have w211589 : dist (circleMap 0 r θ) 0 < ε := by
      rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
      exact hr.2
    obtain ⟨h1, h2⟩ := hball w211589 hs0
    have hY : Y (circleMap 0 r θ) = fun i => circleMap 0 r θ ^ n * V (circleMap 0 r θ) i :=
      funext (w245214 _ hs0)
    rw [w104840 θ hθ]
    refine ⟨h1, ?_⟩
    rw [hY]
    exact w670817 n hr.1 h2
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have w890221 := w517043 b (fun θ => (γ θ, φ + n * θ)) h2π
    (hγ.prodMk (by fun_prop : Continuous fun θ : ℝ => φ + n * θ).continuousOn)
    (fun θ hθ => w392235 _ (w167635 θ hθ).1 (w167635 θ hθ).2)
  simp only [mul_zero, add_zero, hg, w841441] at w890221
  refine ⟨b (γ 0, φ + 2 * Real.pi * n), fun t => ?_⟩
  have w498994 := w760055 A.c b w037828 (γ 0) φ t n
  rw [show φ + n * (2 * Real.pi) = φ + 2 * Real.pi * n by ring] at w890221
  rw [w890221, w498994, ha]
  ring

end w439130.w705092.Order
