import P.M89383

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w474691
open w772194 (v506607 w142498)

open v728938

variable {X : Type} [TopologicalSpace X] {C : w166840 X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r ρ : ℝ}

omit [TopologicalSpace X] in
theorem w375023 (C : w166840 X 1) (g : X → ℝ≥0∞) :
    C.v296260 g = ∫⁻ z : ℂ, ∑' x : C.v288850 (fun _ => z), g x := by
  have h := (volume_preserving_funUnique (Fin 1) ℂ).symm _
  exact (h.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurableEmbedding _).symm

theorem w455539 (sh : w742713) (hC : C.w169128) (hρ : 0 < ρ) {g : X → ℝ≥0}
    (hg : ContinuousOn g C.Ω) : ∫⁻ z in (w798172 C.Δ ρ)ᶜ, ∑' x : C.v288850 (fun _ => z), (g x : ℝ≥0∞) < ⊤ := by
  obtain ⟨c, hc⟩ := w089504 sh hC (w361533 C.Δ ρ)
    (fun z hz => w640680 hρ hz) (NNReal.continuous_coe.comp_continuousOn hg)
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => (C.v957260 : ℝ≥0∞) * ENNReal.ofReal c)
    (w058174 C.Δ ρ).measurableSet.compl fun z hz => ?_) ?_
  · obtain ⟨t, ht, τ, -, -, hτ⟩ := w653116 sh hC (w640680 hρ hz)
    have hb := hτ _ (mem_ball_self ht)
    rw [w296567 hb fun x => (g x : ℝ≥0∞)]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal c) fun i _ => ?_).trans (by simp)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hc z hz _ (hb.mapsTo (mem_univ i))))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
      (w361533 C.Δ ρ).measure_lt_top

theorem w901344 (h : C.w038698 β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (g : X → ℝ≥0∞) (z : ℂ) :
    (w798172 C.Δ ρ).indicator (fun z => ∑' x : C.v288850 (fun _ => z), g x) z =
      ∑ i, ∑' s : ↥(w940834 (e i) ρ ∩ w946858 (β i) (e i) ⁻¹' {z}), g (σ i s) := by
  by_cases hz : z ∈ w798172 C.Δ ρ
  · have hb := w372419 h hρ hρr hz
    rw [indicator_of_mem hz, ← (hb.equiv _).tsum_eq fun x => g x,
      ← tsum_fintype (L := SummationFilter.unconditional _), ← ENNReal.tsum_sigma]
    exact (Equiv.subtypeProdEquivSigmaSubtype fun i s => s ∈ w940834 (e i) ρ ∩ w946858 (β i) (e i) ⁻¹' {z}).tsum_eq
      fun w => g (σ w.1 w.2)
  · rw [indicator_of_notMem hz]
    refine (Finset.sum_eq_zero fun i _ => ENNReal.tsum_eq_zero.2 fun s => absurd ?_ hz).symm
    rw [← mem_singleton_iff.1 (mem_preimage.1 s.2.2)]
    exact (w769648 h hρ hρr i (w127132 _ hρr s.2.1)).2 s.2.1

end w439130.w705092.v776857.w474691
