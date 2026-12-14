module
public import P.M52630

@[expose] public section

noncomputable section

namespace w439130.w611278

open MeasureTheory

private lemma w283486 (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

theorem w908557 : w576517 := by
  intro w883164 hCA w432594 g M hM L _ F _ _ ρ s τ σ ε m c hτ hε w441061 hhom w005232 w003287 hc
  obtain ⟨U, X, H, hU, hX, hH, w912463, w557215⟩ :=
    w432594 g M hM L F ρ s τ σ ε m hτ hε w441061 hhom w005232 w003287
  have hA : MeasurableSet (w997552 τ M) := (w883164 g τ M hτ).1
  have hae : ∀ᵐ u ∂(volume.restrict (U ∩ w997552 τ M)),
      (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
    filter_upwards [ae_restrict_mem (hU.measurableSet.inter hA), ae_restrict_of_ae w912463,
      ae_restrict_of_ae hc] with u hu hd hcu
    rw [w283486, hd hu.1, hcu]
  calc m.w484065 s
      ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ w997552 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
        lintegral_mono w557215
    _ ≤ ∫⁻ u in U ∩ w997552 τ M, (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 :=
        hCA g U (w997552 τ M) X H hU hA hX hH.continuousOn
    _ = ∫⁻ _ in U ∩ w997552 τ M, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
    _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ w997552 τ M) := setLIntegral_const _ _
    _ ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (w997552 τ M) :=
        by gcongr; exact Set.inter_subset_right

end w439130.w611278
