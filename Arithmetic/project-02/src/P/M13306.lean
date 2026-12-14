import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w715604

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate Manifold
open w772194 (v506607 w142498 w292380 v809484 w117638 w984732 w553128 w737356)

theorem w818079 {n : ℕ} {K O : Set (v506607 n)} (hK : IsCompact K) (hO : IsOpen O) (w458523 : K ⊆ O) :
    ∃ ζ : v506607 n → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      ∀ y ∈ K, ∀ᶠ z in 𝓝 y, ζ z = 1 := by
  obtain ⟨δ, hδ, w550570⟩ := hK.exists_cthickening_subset_open hO w458523
  have hint : K ⊆ interior (cthickening δ K) :=
    (self_subset_thickening hδ K).trans (thickening_subset_interior_cthickening δ K)
  obtain ⟨f, hf1, w029106, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, v506607 n)
    (n := ⊤) hK.isClosed hint
  have hsupp : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra h
    exact hx (w029106 x h)
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ?_, hsupp.trans w550570, ?_⟩
  · exact (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) hsupp
  · intro y hy
    exact (eventually_nhdsSet_iff_forall.mp hf1) y hy

theorem w847433 {n : ℕ} {g : v506607 n → ℂ} {y : v506607 n} {c : ℂ} (h : g =ᶠ[𝓝 y] fun _ => c)
    (v : v506607 n) : v809484 g y v = 0 ∧ w117638 g y v = 0 := by
  have hf : fderiv ℝ g y = 0 := by rw [h.fderiv_eq]; exact fderiv_const_apply c
  simp [w772194.v809484, w772194.w117638, hf]

theorem w112870 (hF : v825168) {n : ℕ} {g : v506607 n → ℂ} (hg : ContDiff ℝ ∞ g)
    (w783857 : HasCompactSupport g) (v : v506607 n) :
    Continuous (fun y => v809484 g y v) ∧ HasCompactSupport (fun y => v809484 g y v) ∧
      Continuous (fun y => w117638 g y v) ∧ HasCompactSupport (fun y => w117638 g y v) := by
  have hs : ∀ y, y ∉ tsupport g → v809484 g y v = 0 ∧ w117638 g y v = 0 := fun y hy =>
    w847433 ((notMem_tsupport_iff_eventuallyEq.mp hy).trans (by rfl)) v
  refine ⟨continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).1.continuousAt,
    w783857.mono' fun y hy => ?_,
    continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).2.continuousAt,
    w783857.mono' fun y hy => ?_⟩
  · by_contra h; exact hy (hs y h).1
  · by_contra h; exact hy (hs y h).2

theorem w642268 {n : ℕ} {f g : v506607 n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (w783857 : HasCompactSupport g) : Integrable (fun y => f y * g y) :=
  hf.integrable_mul (hg.memLp_of_hasCompactSupport w783857 (p := 2))

theorem w357514 {n : ℕ} {f g : v506607 n → ℂ} (hg : Continuous g) (w783857 : HasCompactSupport g)
    (hf : MemLp f 2) : MemLp (fun y => g y * f y) 2 :=
  (hg.memLp_top_of_hasCompactSupport w783857 volume).fun_mul hf

theorem v044035 (w537204 : w032377) (hW : w854264) : w672570 := by
  intro n O φ τ α b hO hφ hτ hα hb w710622 w157548
  obtain ⟨w925897, w242877, w993450, w551961⟩ := hτ
  obtain ⟨ζ, w718756, w745958, w826106, hζ1⟩ := w818079 w242877 hO w993450
  obtain ⟨ζ', w868295, w491212, w787609, w264894⟩ := w818079 w745958 hO w826106
  have hF := w537204.first
  have hS := w537204.second
  set w679713 : v506607 n → ℂ := fun y => ((ζ y : ℝ) : ℂ) with w659722
  have w418913 : ContDiff ℝ ∞ w679713 := Complex.ofRealCLM.contDiff.comp w718756
  have w112667 : HasCompactSupport w679713 := w745958.comp_left Complex.ofReal_zero
  have hout : ∀ y, y ∉ tsupport ζ → ζ y = 0 ∧ ∀ v, v809484 w679713 y v = 0 ∧ w117638 w679713 y v = 0 :=
    fun y hy => ⟨image_eq_zero_of_notMem_tsupport hy, fun v => w847433 (c := 0)
      ((notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z hz => by simp [w659722, hz]) v⟩
  have w660186 : ∀ y ∈ tsupport τ, ζ y = 1 ∧ ∀ v, v809484 w679713 y v = 0 ∧ w117638 w679713 y v = 0 :=
    fun y hy => ⟨(hζ1 y hy).self_of_nhds, fun v => w847433 (c := 1)
      ((hζ1 y hy).mono fun z hz => by simp [w659722, hz]) v⟩
  set w190294 : v506607 n → ℝ := fun y => ζ' y * φ y with w271745
  have hφt : ContDiff ℝ ∞ w190294 := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ O
    · exact w868295.contDiffAt.mul (hφ.contDiffAt (hO.mem_nhds hy))
    · have h0 : w190294 =ᶠ[𝓝 y] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hy (w787609 h)).mono fun z hz => by
          simp [w271745, show ζ' z = 0 from hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have w324357 : ∀ y ∈ tsupport ζ, w190294 =ᶠ[𝓝 y] φ := fun y hy =>
    (w264894 y hy).mono fun z hz => by simp [w271745, hz]
  set w231305 := O.indicator α with w550860
  set w635820 := O.indicator b with w725255
  have w902626 : MemLp w231305 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hα
  have hbO : MemLp w635820 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hb
  have w457566 : ∀ j, MemLp (fun y => w231305 y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' w902626
  set c : Fin n → v506607 n → ℂ := fun j y => (Real.exp (-w190294 y) : ℂ) * v809484 w679713 y (w984732 j) with w215133
  have hc : ∀ j, Continuous (c j) ∧ HasCompactSupport (c j) := fun j => by
    obtain ⟨h1, h2, -, -⟩ := w112870 hF w418913 w112667 (w984732 j)
    exact ⟨(Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)).mul h1,
      h2.mul_left⟩
  set w192618 : v506607 n → v506607 n := fun y => w679713 y • w231305 y with w243415
  set w320200 : v506607 n → ℂ := fun y => w679713 y * w635820 y + ∑ j, c j y * w231305 y j with w099070
  set γ : Fin n → Fin n → v506607 n → ℂ :=
    fun j k y => w117638 w679713 y (w984732 j) * w231305 y k - w117638 w679713 y (w984732 k) * w231305 y j with w173731
  have hαt : MemLp w192618 2 := (w418913.continuous.memLp_top_of_hasCompactSupport w112667 volume).smul w902626
  have w049118 : ∀ j, MemLp (fun y => w192618 y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hαt
  have hbt : MemLp w320200 2 := (w357514 w418913.continuous w112667 hbO).add
    (memLp_finsetSum _ fun j _ => w357514 (hc j).1 (hc j).2 (w457566 j))
  have hγ : ∀ j k, MemLp (γ j k) 2 := fun j k => by
    obtain ⟨-, -, hj1, hj2⟩ := w112870 hF w418913 w112667 (w984732 j)
    obtain ⟨-, -, w578897, w053627⟩ := w112870 hF w418913 w112667 (w984732 k)
    exact (w357514 hj1 hj2 (w457566 k)).sub (w357514 w578897 w053627 (w457566 j))
  obtain ⟨R, hR⟩ : ∃ R, tsupport ζ ⊆ closedBall 0 R := w745958.isBounded.subset_closedBall 0
  have w014494 : ∀ y : v506607 n, R < ‖y‖ → y ∉ tsupport ζ := fun y hy h => by
    have := hR h
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have w864190 : tsupport w679713 ⊆ tsupport ζ := tsupport_comp_subset Complex.ofReal_zero ζ
  have w600906 : w957999 univ w192618 γ := by
    intro θ hθ j k
    simp only [Measure.restrict_univ]
    set ψ : v506607 n → ℂ := fun z => θ z * w679713 z with w988442
    have hψ : w553128 O ψ :=
      (hS.parts n O θ w679713 (w984732 j) hO hθ.1.contDiffOn ⟨w418913, w112667, w864190.trans w826106⟩).1
    have hc0 := w710622 ψ hψ j k
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hc0
    have hdψ : ∀ y v, w117638 ψ y v = θ y * w117638 w679713 y v + w117638 θ y v * w679713 y := fun y v =>
      (hF.ring n θ w679713 y v (hθ.1.differentiable (by simp) y)
        (w418913.differentiable (by simp) y)).2.2.2.2.2
    have hA : ∀ y, O.indicator (fun y => α y k * w117638 ψ y (w984732 j) - α y j * w117638 ψ y (w984732 k)) y
        = γ j k y * θ y + (w192618 y k * w117638 θ y (w984732 j) - w192618 y j * w117638 θ y (w984732 k)) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        simp only [w173731, w243415, w550860, indicator_of_mem hy, hdψ, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [indicator_of_notMem hy]
        simp [w173731, w243415, w550860, indicator_of_notMem hy]
    have hi1 : Integrable (fun y => γ j k y * θ y) := w642268 (hγ j k) hθ.1.continuous hθ.2.1
    have w264240 : Integrable (fun y => w192618 y k * w117638 θ y (w984732 j) - w192618 y j * w117638 θ y (w984732 k)) := by
      obtain ⟨-, -, hj1, hj2⟩ := w112870 hF hθ.1 hθ.2.1 (w984732 j)
      obtain ⟨-, -, w578897, w053627⟩ := w112870 hF hθ.1 hθ.2.1 (w984732 k)
      exact (w642268 (w049118 k) hj1 hj2).sub (w642268 (w049118 j) w578897 w053627)
    rw [← integral_indicator hO.measurableSet] at hc0
    simp only [hA] at hc0
    rw [integral_add hi1 w264240] at hc0
    linear_combination hc0
  have w662915 : w376660 univ (fun y => Real.exp (-w190294 y) • w192618 y) w320200 := by
    intro θ hθ
    simp only [Measure.restrict_univ]
    set ψ : v506607 n → ℂ := fun z => θ z * w679713 z with w988442
    have hψ : w553128 O ψ :=
      (hS.parts n O θ w679713 0 hO hθ.1.contDiffOn ⟨w418913, w112667, w864190.trans w826106⟩).1
    have w579870 := w157548 ψ hψ
    have hdψ : ∀ y v, v809484 ψ y v = θ y * v809484 w679713 y v + v809484 θ y v * w679713 y := fun y v =>
      (hF.ring n θ w679713 y v (hθ.1.differentiable (by simp) y)
        (w418913.differentiable (by simp) y)).2.2.2.2.1
    set S : v506607 n → ℂ := fun y => ∑ j, w231305 y j * (c j y * θ y) with w457018
    have hP : ∀ y, O.indicator (fun y => b y * ψ y) y = w635820 y * (w679713 y * θ y) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy, w725255, indicator_of_mem hy, w988442]
        ring
      · rw [indicator_of_notMem hy, w725255, indicator_of_notMem hy, zero_mul]
    have hQ : ∀ y, O.indicator (fun y => ∑ j, (Real.exp (-φ y) • α y) j * v809484 ψ y (w984732 j)) y
        = (∑ j, (Real.exp (-w190294 y) • w192618 y) j * v809484 θ y (w984732 j)) + S y := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        by_cases hz : y ∈ tsupport ζ
        · have he : w190294 y = φ y := (w324357 y hz).self_of_nhds
          simp only [w457018, w215133, w243415, w550860, indicator_of_mem hy, he, hdψ,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
          ring
        · obtain ⟨h1, h2⟩ := hout y hz
          have h3 : w679713 y = 0 := by simp [w659722, h1]
          simp only [w457018, w215133, w243415, hdψ, (h2 _).1, h3, mul_zero, zero_mul, add_zero,
            smul_zero, zero_smul, Pi.zero_apply, Finset.sum_const_zero]
      · rw [indicator_of_notMem hy]
        simp [w457018, w243415, w550860, indicator_of_notMem hy]
    have w860653 : ∀ y, w320200 y * θ y = w635820 y * (w679713 y * θ y) + S y := by
      intro y
      simp only [w099070, w457018, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have w370917 : Integrable (fun y => w635820 y * (w679713 y * θ y)) :=
      w642268 hbO (w418913.continuous.mul hθ.1.continuous) hθ.2.1.mul_left
    have w609057 : Integrable S := integrable_finsetSum _ fun j _ =>
      w642268 (w457566 j) ((hc j).1.mul hθ.1.continuous) (hc j).2.mul_right
    have w769206 : Integrable (fun y => ∑ j, (Real.exp (-w190294 y) • w192618 y) j * v809484 θ y (w984732 j)) :=
      integrable_finsetSum _ fun j _ => by
        obtain ⟨h1, h2, -, -⟩ := w112870 hF hθ.1 hθ.2.1 (w984732 j)
        have hg : Continuous (fun y => ((Real.exp (-w190294 y) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)
        refine (w642268 (g := fun y => ((Real.exp (-w190294 y) : ℝ) : ℂ) * v809484 θ y (w984732 j)) (w049118 j)
          (hg.mul h1) h2.mul_left).congr (ae_of_all _ fun y => ?_)
        simp only
        rw [Pi.smul_apply, Complex.real_smul]
        ring
    simp_rw [w860653]
    rw [integral_add w370917 w609057]
    rw [← integral_indicator hO.measurableSet, ← integral_indicator hO.measurableSet] at w579870
    simp only [hP, hQ] at w579870
    rw [integral_add w769206 w609057] at w579870
    linear_combination w579870
  have w700477 : ∀ y, R < ‖y‖ → w192618 y = 0 ∧ w320200 y = 0 ∧ ∀ j k, γ j k y = 0 := by
    intro y hy
    have h := hout y (w014494 y hy)
    refine ⟨?_, ?_, fun j k => ?_⟩
    · simp [w243415, w659722, h.1]
    · have h3 : w679713 y = 0 := by simp [w659722, h.1]
      simp only [w099070, w215133,   h3, (h.2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
    · simp [w173731, (h.2 _).2]
  have w307406 : ∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0 := by
    intro y hy j k
    have h := w660186 y (subset_tsupport _ (Function.mem_support.2 hy))
    simp [w173731, (h.2 _).2]
  have hW' := hW n w190294 τ w192618 w320200 γ R hφt w925897 w551961 hαt hbt hγ w700477 w307406 w600906 w662915
  have heq : ∀ y, w316019 τ w190294 y (w192618 y) (w320200 y) = w316019 τ φ y (α y) (b y) := by
    intro y
    by_cases hy : y ∈ tsupport τ
    · obtain ⟨h1, h2⟩ := w660186 y hy
      have w598112 : y ∈ O := w993450 hy
      have ha : w192618 y = α y := by simp [w243415, w659722, h1, w550860, indicator_of_mem w598112]
      have hb' : w320200 y = b y := by
        have h3 : w679713 y = 1 := by simp [w659722, h1]
        simp only [w099070, w215133, h3, (h2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
          add_zero, one_mul, w725255, indicator_of_mem w598112]
      rw [ha, hb']
      have w493138 : y ∈ tsupport ζ := subset_tsupport _ (by simp [h1])
      exact (hS.w254452 n τ τ w190294 φ y (α y) (b y)).1 EventuallyEq.rfl (w324357 y w493138)
    · rw [(hS.w254452 n τ τ w190294 w190294 y (w192618 y) (w320200 y)).2 hy,
        (hS.w254452 n τ τ φ φ y (α y) (b y)).2 hy]
  simp only [heq] at hW'
  have h0 : ∀ y ∉ O, w316019 τ φ y (α y) (b y) = 0 := fun y hy =>
    (hS.w254452 n τ τ φ φ y (α y) (b y)).2 fun h => hy (w993450 h)
  refine ⟨hW'.1.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact hW'.2

end w715604


theorem w715604 : w435034 := by
  exact w439130.w705092.v651840.w715604.v044035

end w439130.w705092.v651840
