module
public import P.M38405
public import P.M33468

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w287580
open MeasureTheory Set
open scoped ENNReal

private theorem w839995 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F ψ : α → ℝ≥0∞} (hF : ∫⁻ x, F x ∂μ < ∞) (h : ∀ x, ψ x ≠ 0 → F x = ∞) :
    ∫⁻ x, ψ x ∂μ = 0 := by
  obtain ⟨m, hm, w542088, w835561⟩ := exists_measurable_le_lintegral_eq μ ψ
  rw [w835561]
  have w898539 : MeasurableSet (m ⁻¹' {0})ᶜ := (hm (measurableSet_singleton 0)).compl
  have hle : (m ⁻¹' {0})ᶜ.indicator (fun _ => ∞) ≤ F := fun x => by
    by_cases hx : x ∈ (m ⁻¹' {0})ᶜ
    · have w978027 : m x ≠ 0 := hx
      have hψ : ψ x ≠ 0 := fun h0 => w978027 (le_antisymm ((w542088 x).trans h0.le) (zero_le))
      rw [Set.indicator_of_mem hx, h x hψ]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have hS : μ (m ⁻¹' {0})ᶜ = 0 := by
    by_contra w713276
    have h1 : ∫⁻ x, (m ⁻¹' {0})ᶜ.indicator (fun _ => ∞) x ∂μ ≤ ∫⁻ x, F x ∂μ :=
      lintegral_mono hle
    rw [lintegral_indicator_const w898539, ENNReal.top_mul w713276] at h1
    exact absurd (h1.trans_lt hF) (lt_irrefl _)
  exact (lintegral_eq_zero_iff hm).2 (ae_iff.2 hS)

private theorem w174477 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {F : α → ℝ≥0∞} {G : β → ℝ≥0∞}
    (hF : ∫⁻ x, F x ∂μ < ∞) (hG : ∫⁻ y, G y ∂ν < ∞) :
    ∫⁻ z, F z.1 * G z.2 ∂μ.prod ν = (∫⁻ x, F x ∂μ) * ∫⁻ y, G y ∂ν := by
  refine le_antisymm ?_ ?_
  · refine (lintegral_prod_le _).trans ?_
    rcases eq_or_ne (∫⁻ y, G y ∂ν) 0 with h0 | h0
    · rw [w839995 hF fun x hx => ?_]
      · exact zero_le
      · by_contra w644548
        exact hx (by rw [lintegral_const_mul' _ _ w644548, h0, mul_zero])
    · calc ∫⁻ x, ∫⁻ y, F x * G y ∂ν ∂μ ≤ ∫⁻ x, F x * ∫⁻ y, G y ∂ν ∂μ := by
            refine lintegral_mono fun x => ?_
            by_cases w644548 : F x = ∞
            · rw [w644548, ENNReal.top_mul h0]
              exact le_top
            · rw [lintegral_const_mul' _ _ w644548]
        _ = (∫⁻ x, F x ∂μ) * ∫⁻ y, G y ∂ν := lintegral_mul_const' _ _ hG.ne
  · obtain ⟨F', w096776, w442798, w477029⟩ := exists_measurable_le_lintegral_eq μ F
    obtain ⟨G', w575258, w621891, w141829⟩ := exists_measurable_le_lintegral_eq ν G
    rw [w477029, w141829, ← lintegral_prod_mul w096776.aemeasurable w575258.aemeasurable]
    exact lintegral_mono fun z => mul_le_mul' (w442798 _) (w621891 _)

private theorem w328997 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] : ∀ (n : ℕ) (f : Fin n → X → ℝ≥0∞), (∀ i, ∫⁻ x, f i x ∂μ < ∞) →
      ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ => μ) = ∏ i, ∫⁻ x, f i x ∂μ
  | 0, f, _ => by simp [Measure.pi_univ]
  | n + 1, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have he : ∀ x : Fin (n + 1) → X,
        MeasurableEquiv.piFinSuccAbove (fun _ => X) 0 x = (x 0, fun j : Fin n => x j.succ) :=
        fun x => by
      refine Prod.ext ?_ (funext fun j => ?_) <;>
        simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.removeNth, Fin.tail]
    have hG : ∫⁻ y, ∏ j : Fin n, f j.succ (y j) ∂Measure.pi (fun _ => μ) < ∞ := by
      rw [w328997 μ n (fun j => f j.succ) fun j => hf j.succ]
      exact ENNReal.prod_lt_top fun j _ => hf j.succ
    calc ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi (fun _ => μ)
        = ∫⁻ x, (fun p : X × (Fin n → X) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))
            (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0 x) ∂Measure.pi (fun _ => μ) := by
          congr 1 with x
          rw [he, Fin.prod_univ_succ]
      _ = ∫⁻ p : X × (Fin n → X), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
            ∂μ.prod (Measure.pi fun _ => μ) :=
          hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
            (fun p : X × (Fin n → X) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))
      _ = (∫⁻ x, f 0 x ∂μ) * ∫⁻ y, ∏ j : Fin n, f j.succ (y j) ∂Measure.pi (fun _ => μ) :=
          w174477 (hf 0) hG
      _ = ∏ i, ∫⁻ x, f i x ∂μ := by
          rw [w328997 μ n (fun j => f j.succ) fun j => hf j.succ,
            Fin.prod_univ_succ]

private theorem w497325 {J X : Type*} [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : J → X → ℝ≥0∞) (hf : ∀ j, ∫⁻ x, f j x ∂μ < ∞) :
    ∫⁻ y, ∏ j, f j (y j) ∂Measure.pi (fun _ => μ) = ∏ j, ∫⁻ x, f j x ∂μ := by
  set σ := (Fintype.equivFin J).symm
  have hmp := measurePreserving_piCongrLeft (fun _ : J => μ) σ
  calc ∫⁻ y, ∏ j, f j (y j) ∂Measure.pi (fun _ => μ)
      = ∫⁻ x, (fun y : J → X => ∏ j, f j (y j)) (MeasurableEquiv.piCongrLeft (fun _ => X) σ x)
          ∂Measure.pi (fun _ => μ) :=
        (hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) _).symm
    _ = ∫⁻ x, ∏ i, f (σ i) (x i) ∂Measure.pi (fun _ => μ) := by
        congr 1 with x
        beta_reduce
        rw [← σ.prod_comp]
        simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    _ = ∏ i, ∫⁻ x, f (σ i) x ∂μ := w328997 μ _ _ fun i => hf (σ i)
    _ = ∏ j, ∫⁻ x, f j x ∂μ := σ.prod_comp fun j => ∫⁻ x, f j x ∂μ

private theorem w116278 {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X) (Measure.pi fun _ : ι × κ => μ)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  refine ⟨(MeasurableEquiv.curry ι κ X).measurable, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => μ.toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht hst using hs
  have hmeas : ∀ p : ι × κ, MeasurableSet (t p.1 p.2) := fun p => ht p.1 p.2 (mem_univ _)
  have hpre : MeasurableEquiv.curry ι κ X ⁻¹' univ.pi s = univ.pi fun p : ι × κ => t p.1 p.2 := by
    ext z
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, ← hst, MeasurableEquiv.coe_curry,
      Function.curry_apply, Prod.forall]
  rw [MeasurableEquiv.map_apply, hpre, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hst, Measure.pi_pi]

public theorem w089531 : w337725 := by
  intro J _ g G e f hf
  let Φ : (Fin G → ℂ) ≃ᵐ (J → Fin g → ℂ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℂ) e).trans (MeasurableEquiv.curry J (Fin g) ℂ)
  have hΦ : MeasurePreserving Φ (Measure.pi fun _ => volume)
      (Measure.pi fun _ : J => Measure.pi fun _ : Fin g => (volume : Measure ℂ)) :=
    (w116278 volume).comp
      (measurePreserving_piCongrLeft (fun _ : J × Fin g => (volume : Measure ℂ)) e)
  have w027037 : ∀ (z : Fin G → ℂ) j k, Φ z j k = z (e.symm (j, k)) := fun z j k => by
    simp only [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_curry, Function.curry_apply,
      MeasurableEquiv.coe_piCongrLeft]
    conv_lhs => rw [← e.apply_symm_apply (j, k)]
    rw [Equiv.piCongrLeft_apply_apply]
  calc ∫⁻ z : Fin G → ℂ, ∏ j, f j (fun k => z (e.symm (j, k)))
      = ∫⁻ z, (fun y : J → Fin g → ℂ => ∏ j, f j (y j)) (Φ z) := by
        congr 1 with z
        exact Finset.prod_congr rfl fun j _ => congrArg (f j) (funext fun k => (w027037 z j k).symm)
    _ = ∫⁻ y : J → Fin g → ℂ, ∏ j, f j (y j) :=
        hΦ.lintegral_comp_emb Φ.measurableEmbedding fun y : J → Fin g → ℂ => ∏ j, f j (y j)
    _ = ∏ j, ∫⁻ w, f j w := w497325 (X := Fin g → ℂ) volume f hf

end w287580
end w439130.w611278.Dual
