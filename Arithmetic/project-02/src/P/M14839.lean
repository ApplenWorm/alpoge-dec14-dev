import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w804138

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open w772194 (v506607 v809484 w117638 w984732)

variable {n : ℕ}

theorem v270690 (v a a' : v506607 n) : v908891 v (a + a') = v908891 v a + v908891 v a' := by
  simp [v908891, mul_add, Finset.sum_add_distrib]

theorem w841598 (v a : v506607 n) (c : ℂ) : v908891 v (c • a) = conj c * v908891 v a := by
  simp only [v908891, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem w600190 (v : v506607 n) : v908891 v 0 = 0 := by simp [v908891]

theorem w414656 (v : v506607 n) (c : ℂ) (j : Fin n) : v908891 v (c • w984732 j) = v j * conj c := by
  rw [w841598]
  simp [v908891, w984732, Pi.single_apply, mul_comm]

theorem w865567 {f g : v506607 n → ℂ} {y : v506607 n} (h : f =ᶠ[𝓝 y] g) (z : v506607 n) :
    v809484 f y z = v809484 g y z := by
  simp only [w772194.v809484, h.fderiv_eq]

theorem w123222 (f : v506607 n → v506607 n) (y : v506607 n) (h : f =ᶠ[𝓝 y] 0) :
    w783253 f y = 0 := by
  unfold w783253
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := h.mono fun z hz => by simp [hz]
  rw [w865567 hk]
  simp [w772194.v809484]

theorem w158990 (F : v825168) (f : v506607 n → v506607 n) (θ : v506607 n → ℂ) (j : Fin n)
    (y : v506607 n) (h : f =ᶠ[𝓝 y] fun z => conj (θ z) • w984732 j) :
    w783253 f y = conj (w117638 θ y (w984732 j)) := by
  unfold w783253
  rw [Finset.sum_eq_single j]
  · have hj : (fun z => f z j) =ᶠ[𝓝 y] fun z => conj (θ z) :=
      h.mono fun z hz => by simp [hz, w984732]
    rw [w865567 hj]
    exact (F.star n θ y (w984732 j)).1
  · intro k _ hk
    have hk' : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
      h.mono fun z hz => by simp [hz, w984732, hk]
    rw [w865567 hk']
    simp [w772194.v809484]
  · simp

end w804138

namespace w804138

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open w772194 (v506607 v809484 w117638 w984732)

theorem v044035 : w522299 := by
  intro w292559 w461011 n Y _ _ C w v M hC hw w398848 w573381 hM hest
  have G : C.w265654 := w292559.germ n Y C hC
  have w618418 : C.w370008 := w292559.mass n Y C hC
  have w387038 : C.w738162 := w292559.form n Y C hC
  have w459039 : v825168 := w292559.first
  have := hC.borel
  have hvc : ContinuousOn v C.v202846 := (G.smooth (v506607 n) v w573381).1
  have hsq : ContinuousOn (fun x => ((Real.sqrt (w x) : ℝ) : ℂ)) C.v202846 :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hw)
  let S : Submodule ℂ (Y → v506607 n) :=
    { carrier := {a | C.v374654 a ∧ ∃ K, C.w109665 K a}
      add_mem' := by
        rintro a a' ⟨ha, K, hK⟩ ⟨ha', K', hK'⟩
        refine ⟨(w387038.linear a a' 1 ha ha').1, K ∪ K', hK.1.union hK'.1,
          union_subset hK.2.1 hK'.2.1, fun x hx hxK => ?_⟩
        simp only [mem_union, not_or] at hxK
        simp [hK.2.2 x hx hxK.1, hK'.2.2 x hx hxK.2]
      zero_mem' := by
        refine ⟨fun x _ => ?_, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩
        show ContDiffAt ℝ ∞ (fun _ => (0 : v506607 n)) _
        exact contDiffAt_const
      smul_mem' := by
        rintro c a ⟨ha, K, hK⟩
        refine ⟨(w387038.linear a a c ha ha).2.1, K, hK.1, hK.2.1, fun x hx hxK => ?_⟩
        simp [hK.2.2 x hx hxK] }
  have w092814 : ∀ a : S, C.v374654 (a : Y → v506607 n) ∧ ∃ K, C.w109665 K (a : Y → v506607 n) :=
    fun a => a.2
  have w286148 : ∀ a : S, Integrable (fun x => v908891 (v x) ((a : Y → v506607 n) x)) C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := w092814 a
    have hac : ContinuousOn (a : Y → v506607 n) C.v202846 := (G.smooth (v506607 n) _ ha).1
    have hc : ContinuousOn (fun x => v908891 (v x) ((a : Y → v506607 n) x)) C.v202846 := by
      unfold v908891
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hvc).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply j).comp_continuousOn hac))
    have w120650 : C.w109665 K (fun x => v908891 (v x) ((a : Y → v506607 n) x)) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [hK.2.2 x hx hxK, w600190]⟩
    exact memLp_one_iff_integrable.1 ((w618418.cont ℂ _ hc).2.1 K 1 w120650)
  let D : S → Y → ℂ := fun a x => C.w269440 (a : Y → v506607 n) x * ((Real.sqrt (w x) : ℝ) : ℂ)
  have hD : ∀ a, MemLp (D a) 2 C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := w092814 a
    obtain ⟨hs, -, w982931⟩ := w387038.w269440 _ ha
    have hc : ContinuousOn (D a) C.v202846 := (G.smooth ℂ _ hs).1.mul hsq
    have w120650 : C.w109665 K (D a) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [D, (w982931 K hK).2.2 x hx hxK]⟩
    exact (w618418.cont ℂ _ hc).2.1 K 2 w120650
  have w081924 : ∀ a a' : S, D (a + a') =ᵐ[C.μ] D a + D a' := by
    intro a a'
    filter_upwards [w618418.w709814] with x hx
    simp only [D, Submodule.coe_add, Pi.add_apply]
    rw [((w387038.linear _ _ 1 (w092814 a).1 (w092814 a').1).2.2 x hx).1]
    ring
  have w239453 : ∀ (c : ℂ) (a : S), D (c • a) =ᵐ[C.μ] c • D a := by
    intro c a
    filter_upwards [w618418.w709814] with x hx
    simp only [D, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [((w387038.linear _ _ c (w092814 a).1 (w092814 a).1).2.2 x hx).2]
    ring
  let Λ : S →ₗ[ℂ] ℂ :=
    { toFun := fun a => conj (∫ x, v908891 (v x) ((a : Y → v506607 n) x) ∂C.μ)
      map_add' := fun a a' => by
        simp only [Submodule.coe_add, Pi.add_apply, v270690]
        rw [integral_add (w286148 a) (w286148 a'), map_add]
      map_smul' := fun c a => by
        simp only [Submodule.coe_smul, Pi.smul_apply, w841598, RingHom.id_apply, smul_eq_mul]
        rw [integral_const_mul, map_mul, Complex.conj_conj] }
  have hbound : ∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := w092814 a
    have h1 := hest _ K ha hK
    have h2 : ∫ x, ‖C.w269440 (a : Y → v506607 n) x‖ ^ 2 * w x ∂C.μ = ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
      refine integral_congr_ae ?_
      filter_upwards [w618418.w709814] with x hx
      simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (w398848 x hx).le]
    rw [← h2]
    simpa [Λ] using h1
  obtain ⟨h, w004599, w240610, hΛ⟩ := w461011 Y S C.μ D Λ M hM hD w081924 w239453 hbound
  have hum :
      AEStronglyMeasurable (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) C.μ :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable w004599.aestronglyMeasurable).mul
      (w618418.cont ℂ _ hsq).1).neg
  refine ⟨fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ)), ?_, ?_⟩
  · have hint : Integrable (fun x => ‖h x‖ ^ 2) C.μ := w004599.norm.integrable_sq
    calc ∫⁻ x, ENNReal.ofReal (‖-(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))‖ ^ 2 / w x) ∂C.μ
        = ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) ∂C.μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [w618418.w709814] with x hx
          have hx0 := w398848 x hx
          congr 1
          rw [norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            sq_abs, Real.sq_sqrt hx0.le]
          field_simp
      _ = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂C.μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun x => sq_nonneg ‖h x‖)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal w240610
  intro O σ hσ
  have w186381 : MeasurableSet O := hσ.1.measurableSet
  have w102701 : IsOpen (σ '' O) := (G.w793227 O σ hσ).1
  refine ⟨?_, fun θ hθ j => ?_⟩
  · intro ξ hξ
    obtain ⟨r, hr, w831384⟩ := Metric.isOpen_iff.1 hσ.1 ξ hξ
    have w868228 : ball ξ (r / 2) ⊆ O := (ball_subset_ball (by linarith)).trans w831384
    have w683811 : closure (ball ξ (r / 2)) ⊆ C.base :=
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans
        (w831384.trans hσ.2.1)
    have hBc : IsCompact (closure (ball ξ (r / 2))) := isBounded_ball.isCompact_closure
    have w553526 : C.w166675 (ball ξ (r / 2)) σ :=
      ⟨isOpen_ball, w868228.trans hσ.2.1, hσ.2.2.1.mono w868228, fun z hz => hσ.2.2.2 z (w868228 hz)⟩
    obtain ⟨b, hb⟩ := ((w618418.cont ℂ _ hsq).2.2 _ isOpen_ball hBc w683811).1
    have w527694 : MeasurableSet (C.p ⁻¹' ball ξ (r / 2)) :=
      (isOpen_ball.preimage hC.cont).measurableSet
    have hu : MemLp (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) 2
        (C.μ.restrict (C.p ⁻¹' ball ξ (r / 2))) := by
      refine MemLp.of_le_mul (c := b) (w004599.restrict _) hum.restrict ?_
      filter_upwards [ae_restrict_mem w527694] with x hx
      rw [norm_neg, norm_mul, Complex.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    have hsub : σ '' ball ξ (r / 2) ⊆ C.p ⁻¹' ball ξ (r / 2) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hσ.2.2.2 z (w868228 hz)]
      exact hz
    have hu' := ((w618418.w793227 ℂ _ σ _ w553526).2 2).1 (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
    have : IsFiniteMeasure (volume.restrict (ball ξ (r / 2))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact ⟨ball ξ (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ (by linarith)),
      hu'.integrable one_le_two⟩
  · obtain ⟨hθs, w103763, w736379⟩ := hθ
    let θ' : v506607 n → v506607 n := fun z => conj (θ z) • w984732 j
    have w750978 : ContDiff ℝ ∞ θ' := (Complex.conjCLE.contDiff.comp hθs).smul contDiff_const
    have hsupp : Function.support θ' ⊆ Function.support θ := fun z hz h0 => hz (by simp [θ', h0])
    obtain ⟨w261042, w986460, w867905⟩ :=
      G.lift (v506607 n) O σ θ' hσ w750978 (w103763.mono hsupp) ((closure_mono hsupp).trans w736379)
    have hmem : C.lift O σ θ' ∈ S := ⟨w261042, tsupport θ', w986460⟩
    have hpa : ∀ x, v908891 (v x) (C.lift O σ θ' x) =
        (σ '' O).indicator (fun x => v x j * θ (C.p x)) x := by
      intro x
      by_cases hx : x ∈ σ '' O
      · simp [w310941.lift, hx, θ', w414656]
      · simp [w310941.lift, hx, w600190]
    have hL : ∫ x, v908891 (v x) (C.lift O σ θ' x) ∂C.μ = ∫ ξ in O, v (σ ξ) j * θ ξ := by
      rw [integral_congr_ae (ae_of_all _ hpa), integral_indicator w102701.measurableSet,
        (w618418.w793227 ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun w186381 fun ξ hξ => by simp [hσ.2.2.2 ξ hξ]
    have hR : ∫ x, h x * D ⟨C.lift O σ θ', hmem⟩ x ∂C.μ =
        ∫ ξ in O, h (σ ξ) * (conj (w117638 θ ξ (w984732 j)) * ((Real.sqrt (w (σ ξ)) : ℝ) : ℂ)) := by
      have hae : (fun x => h x * D ⟨C.lift O σ θ', hmem⟩ x) =ᵐ[C.μ] (σ '' O).indicator
          (fun x => h x * (conj (w117638 θ (C.p x) (w984732 j)) * ((Real.sqrt (w x) : ℝ) : ℂ))) := by
        filter_upwards [w618418.w709814] with x hx
        by_cases w538510 : x ∈ σ '' O
        · rw [indicator_of_mem w538510]
          simp only [D, w310941.w269440]
          rw [w158990 w459039 _ θ j _ ((w867905 x hx).1 w538510)]
        · rw [indicator_of_notMem w538510]
          simp only [D, w310941.w269440]
          rw [w123222 _ _ ((w867905 x hx).2 w538510)]
          ring
      rw [integral_congr_ae hae, integral_indicator w102701.measurableSet, (w618418.w793227 ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun w186381 fun ξ hξ => by simp only [hσ.2.2.2 ξ hξ]
    have w350875 := hΛ ⟨C.lift O σ θ', hmem⟩
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at w350875
    rw [hL, hR] at w350875
    have hc := congrArg conj w350875
    rw [Complex.conj_conj, ← integral_conj] at hc
    simp only [Function.comp_apply]
    rw [hc, ← integral_neg]
    congr 1
    funext ξ
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring

end w804138

theorem w804138 : w522299 := by
  exact w804138.v044035

end w439130.w705092.v651840
