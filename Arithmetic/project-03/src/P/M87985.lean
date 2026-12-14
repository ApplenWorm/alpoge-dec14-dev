module
public import P.M18511
import P.M59562

public section

noncomputable section

namespace w439130.w611278

open MeasureTheory w429382

variable {g : ℕ}

private lemma w804787 (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

private lemma w820967 (f d : ℂ) :
    ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 = (‖f * d‖₊ : ENNReal) ^ 2 := by
  rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
    ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

private lemma w100161 {X : (Fin g → ℂ) → Fin g → ℂ} {u : Fin g → ℂ}
    (hX : DifferentiableAt ℂ X u) :
    ((fderiv ℂ X u).restrictScalars ℝ).det = Complex.normSq
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det := by
  have hdx : ∀ j, DifferentiableAt ℂ (fun v => X v j) u := differentiableAt_pi.1 hX
  have w929662 : fderiv ℂ X u = ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => X v j) u :=
    fderiv_pi hdx
  rw [w920111, w929662]
  rfl

theorem w583713 : w399786 := by
  intro w883164 hCA w432594 w784561 w627135 g M hM L _ F _ _ ρ s τ σ ε m c w926297 w401770 hc
  obtain ⟨m', hle, w721131, hcoeff, w003287⟩ := w784561 g M hM L F ρ w401770 m
  have w337240 : w248793 hM m s τ σ ε = w248793 hM m' s τ σ ε := by
    funext z
    simp only [w248793, w721131, hcoeff]
  have hc' : ∀ᵐ z, w248793 hM m' s τ σ ε z = c := by rwa [← w337240]
  rw [w627135 g L _ m m' hle w721131 hcoeff s]
  obtain ⟨U, X, H, hU, w654338, hX, hH, w912463, w557215, w501435⟩ :=
    w432594 g M hM L F ρ s τ σ ε m' w926297 w003287
  have hτ : w137641 τ := w926297.1
  set P := w997552 τ (M : ℝ) with w799076
  have hA : MeasurableSet P := (w883164 g τ M hτ).1
  have w600352 : MeasurableSet (U ∩ P) := hU.measurableSet.inter hA
  have w728137 : ∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
    filter_upwards [w912463, hc'] with u hd hcu hu
    rw [hd hu, hcu]
  have w822235 : volume (U ∩ P) = volume P := by
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    calc volume P ≤ volume (U ∩ P ∪ P \ U) := measure_mono fun u hu => by
          by_cases h : u ∈ U
          · exact Or.inl ⟨h, hu⟩
          · exact Or.inr ⟨hu, h⟩
      _ ≤ volume (U ∩ P) + volume (P \ U) := measure_union_le _ _
      _ = volume (U ∩ P) := by rw [w654338, add_zero]
  refine le_antisymm ?_ ?_
  ·
    have hae : ∀ᵐ u ∂(volume.restrict (U ∩ P)),
        (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
      filter_upwards [ae_restrict_mem w600352, ae_restrict_of_ae w728137] with u hu hpu
      rw [w804787, hpu hu.1]
    calc m'.w484065 s
        ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono w557215
      _ ≤ ∫⁻ u in U ∩ P, (‖(Matrix.of fun j k : Fin g =>
            fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
            (‖H u‖₊ : ENNReal) ^ 2 :=
          hCA g U P X H hU hA hX hH.continuousOn
      _ = ∫⁻ _ in U ∩ P, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ P) := setLIntegral_const _ _
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume P := by rw [w822235]
  ·
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    set N := toMeasurable volume {u | ¬ (u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c)} with hN
    have w595136 : volume N = 0 := by
      rw [hN, measure_toMeasurable]
      exact w728137
    set S := (U ∩ P) \ N with hS
    have w898539 : MeasurableSet S := w600352.diff (measurableSet_toMeasurable _ _)
    have w277348 : ∀ u ∈ S, u ∈ U ∧ H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
      intro u hu
      refine ⟨hu.1.1, ?_⟩
      by_contra h
      exact hu.2 (subset_toMeasurable _ _ fun h' => h (h' hu.1.1))
    have w660390 : ∀ u ∈ S, DifferentiableAt ℂ X u := fun u hu =>
      hX.differentiableAt (hU.mem_nhds (w277348 u hu).1)
    have hfd : ∀ u ∈ S, HasFDerivWithinAt X ((fderiv ℂ X u).restrictScalars ℝ) S u :=
      fun u hu => ((w660390 u hu).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have w994962 : ∀ u ∈ S, ((fderiv ℂ X u).restrictScalars ℝ).det ≠ 0 := by
      intro u hu h0
      rw [w100161 (w660390 u hu), Complex.normSq_eq_zero] at h0
      have hg := (w277348 u hu).2
      rw [h0, mul_zero] at hg
      exact hc0 hg.symm
    have w317694 : volume S = volume P := by
      rw [hS, measure_sdiff_null w595136, w822235]
    have hlhs : ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 * volume S := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun w898539 fun u hu => ?_
      rw [w100161 (w660390 u hu), w820967, (w277348 u hu).2]
    let incl : ∀ z : Fin g → ℂ, {u // u ∈ S ∧ X u = z} → {u // u ∈ U ∩ P ∧ X u = z} :=
      fun z u => ⟨u.1, u.2.1.1, u.2.2⟩
    have hincl : ∀ z, Function.Injective (incl z) := by
      intro z u u' h
      have h' : (incl z u).1 = (incl z u').1 := congrArg Subtype.val h
      exact Subtype.ext h'
    calc (‖c‖₊ : ENNReal) ^ 2 * volume P
        = ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
          (‖H u‖₊ : ENNReal) ^ 2 := by rw [hlhs, w317694]
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ S ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          w686978 volume w898539 hfd w994962 _
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono fun z =>
            ENNReal.tsum_comp_le_tsum_of_injective (hincl z) fun u => (‖H u.1‖₊ : ENNReal) ^ 2
      _ ≤ m'.w484065 s := lintegral_mono_ae w501435

end w439130.w611278
