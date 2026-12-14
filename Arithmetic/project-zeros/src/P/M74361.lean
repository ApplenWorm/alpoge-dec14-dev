module

public import P.M81685
import P.M96915
import P.M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace w357961.w371586
open w919496 w694147
variable {L : Type*} [w694147 L]

theorem w346313 (S : L) (x : w560912 L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => w919496.w472769 (inf_le_inf_left S (x.anti h))

theorem w070976 (x : w560912 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have h := w694147.w630051 (a := fun b : Iio a => x.step b) fun _ _ h => x.anti h
  rw [iInf_subtype'', ← x.left] at h
  obtain ⟨b, hb⟩ := (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩

theorem w045848 (S : L) (x : w560912 L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨b, hb, w573381⟩ := w070976 x a hε
  refine ⟨a - b, sub_pos.2 hb, fun {c} hc hd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hd ⊢
  have h2 := w919496.w181751 S (x.anti (mem_Iic.1 hc))
  have h3 := w919496.w472769 (x.anti (show b ≤ c by linarith))
  constructor <;> linarith [w346313 S x (mem_Iic.1 hc)]

theorem w650305 (S : L) (x : w560912 L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have h := w694147.w630051 (a := fun a => S ⊓ x.step a)
    fun _ _ h => inf_le_inf_left S (x.anti h)
  rwa [le_bot_iff.1 ((iInf_mono fun a => inf_le_right).trans x.bot.le), w694147.val_bot] at h

theorem w594273 (S : L) (x : w560912 L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have hl := w694147.w377091
    (Antitone.directed_le fun _ _ h => inf_le_inf_left S (x.anti h))
  rw [← w694147.w140345 x.anti.directed_le, x.top, inf_top_eq] at hl
  exact hl.ciSup_eq ▸ tendsto_atBot_ciSup (w346313 S x) hl.bddAbove

theorem w928166 (x : w560912 L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  have anti : Antitone fun a => val (S ⊓ x.step a) - val (T ⊓ x.step a) := fun a b hab => by
    have := w919496.w181751 T (inf_le_inf_left S (x.anti hab))
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 h] at this
    linarith
  refine w199600 (M := val S) anti
    (fun a => (w045848 S x a).sub (w045848 T x a))
    (by simpa using (w650305 S x).sub (w650305 T x)) fun a => ?_
  linarith [w694147.w919790 (T ⊓ x.step a), w919496.w472769 (inf_le_left : S ⊓ x.step a ≤ S)]

def slice (x : w560912 L) (S : L) : Measure ℝ := (w928166 x (bot_le : ⊥ ≤ S)).choose

instance (x : w560912 L) (S : L) : IsFiniteMeasure (slice x S) :=
  (w928166 x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem w234437 (x : w560912 L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  have := (w928166 x (bot_le : ⊥ ≤ S)).choose_spec.2 a
  rwa [bot_inf_eq, w694147.val_bot, sub_zero] at this

private theorem w633281 (x : w560912 L) (S : L) (a : ℝ) :
    slice x S (Ici a) = ENNReal.ofReal (val (S ⊓ x.step a)) := by
  rw [← w234437, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem w629090 (x : w560912 L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, hρ, w538380⟩ := w928166 x h
  refine (Measure.le_add_right (ν' := ρ) le_rfl).trans_eq (Measure.ext_of_Ici _ _ fun a => ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [← measureReal_def, w234437, w538380]
  ring

theorem w042766 (x : w560912 L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  refine tendsto_nhds_unique (tendsto_measure_Ici_atBot _) ?_
  simpa only [w633281] using ENNReal.tendsto_ofReal (w594273 S x)

theorem w254733 (x y : w560912 L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  have top := w594273 ⊤ y
  have zero := w650305 ⊤ y
  simp only [top_inf_eq] at top zero
  obtain ⟨ν, hν, w451795⟩ := w126647 (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun _ => w629090 x le_top) (fun _ _ h => w629090 x (y.anti h))
    (fun t ht => (w042766 x ⊤).trans_le <| le_of_tendsto' (ENNReal.tendsto_ofReal top)
      fun b => by simpa [w042766] using ht b)
    fun t ht => le_zero_iff.1 <| by
      simpa using ge_of_tendsto' (ENNReal.tendsto_ofReal zero)
        fun b => by simpa [w042766] using ht b
  refine ⟨ν, hν, fun a b => ?_⟩
  obtain ⟨h1, h2⟩ := w451795 (Ici a) measurableSet_Ici b
  simp only [w633281, inf_comm (y.step _)] at h1 h2
  have hc := (w045848 (x.step a) y b).mono Iio_subset_Iic_self
  rw [measureReal_def, le_antisymm (ge_of_tendsto (ENNReal.tendsto_ofReal hc)
    (eventually_nhdsWithin_of_forall h2)) h1, ENNReal.toReal_ofReal (w694147.w919790 _)]

end w357961.w371586
