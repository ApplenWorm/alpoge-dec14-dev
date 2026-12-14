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
  fun _ _ h => w472769 (inf_le_inf_left S (x.anti h))

theorem w070976 (x : w560912 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := nonempty_Iio_subtype
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b :=
    Antitone.directed_ge fun b c h => x.anti (Subtype.coe_le_coe.2 h)
  have w700060 := w213685 dir
  rw [iInf_subtype'', ← x.left] at w700060
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := w700060.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩

theorem w045848 (S : L) (x : w560912 L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb using ht.trans_le (w346313 S x hb)
  · obtain ⟨c, hc, lt⟩ := w070976 x a (sub_pos.2 ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc)] with b hb
    linarith [w346313 S x hb, w181751 S (x.anti hc.le)]

theorem w650305 (S : L) (x : w560912 L) : Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have lim := w630051 x.anti
  rw [x.bot, val_bot] at lim
  exact squeeze_zero (fun _ => w919790 _) (fun _ => w472769 inf_le_right) lim

theorem w594273 (S : L) (x : w560912 L) : Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have lim := w446637 (a := fun a : ℝᵒᵈ => x.step (OrderDual.ofDual a)) fun _ _ h => x.anti h
  have lim' : Tendsto (fun a => val (x.step a)) atBot (𝓝 (val (⊤ : L))) := x.top ▸ lim
  have low : Tendsto (fun a => val S - (val (⊤ : L) - val (x.step a))) atBot (𝓝 (val S)) := by
    simpa using (lim'.const_sub (val (⊤ : L))).const_sub (val S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun a => ?_) fun a => w472769 inf_le_left
  have := w181751 S (le_top : x.step a ≤ ⊤)
  rw [inf_top_eq] at this
  dsimp only
  linarith

theorem w928166 (x : w560912 L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  refine w199600 (M := v296260 L) (fun a b hab => ?_)
    (fun a => (w045848 S x a).sub (w045848 T x a))
    (by simpa using (w650305 S x).sub (w650305 T x)) fun a => ?_
  · have mod := w391512 (S ⊓ x.step b) (T ⊓ x.step a)
    have meet : S ⊓ x.step b ⊓ (T ⊓ x.step a) = T ⊓ x.step b := by
      rw [inf_inf_inf_comm, inf_eq_right.2 h, inf_eq_left.2 (x.anti hab)]
    have join : val (S ⊓ x.step b ⊔ T ⊓ x.step a) ≤ val (S ⊓ x.step a) :=
      w472769 (sup_le (inf_le_inf_left S (x.anti hab)) (inf_le_inf_right _ h))
    rw [meet] at mod
    linarith
  · linarith [w021539 (S ⊓ x.step a), w919790 (T ⊓ x.step a)]

def slice (x : w560912 L) (S : L) : Measure ℝ := (w928166 x (bot_le : ⊥ ≤ S)).choose

instance (x : w560912 L) (S : L) : IsFiniteMeasure (slice x S) := (w928166 x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem w234437 (x : w560912 L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  rw [slice, (w928166 x (bot_le : ⊥ ≤ S)).choose_spec.2, bot_inf_eq, val_bot, sub_zero]

theorem w629090 (x : w560912 L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, _, hρ⟩ := w928166 x h
  have : slice x S = slice x T + ρ := Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 <| by
    rw [measureReal_add_apply, hρ, w234437, w234437, add_sub_cancel]
  exact this ▸ Measure.le_add_right le_rfl

theorem w042766 (x : w560912 L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  have lim := tendsto_measure_Ici_atBot (slice x S)
  simp only [← ofReal_measureReal (measure_ne_top (slice x S) (Ici _)), w234437] at lim
  exact tendsto_nhds_unique lim (ENNReal.tendsto_ofReal (w594273 S x))

theorem w254733 (x y : w560912 L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  obtain ⟨ν, _, hν⟩ := w126647 (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun b => w629090 x le_top) (fun b c h => w629090 x (y.anti h))
    (fun t ht => by
      simp only [w042766] at ht ⊢
      simpa only [top_inf_eq] using
        le_of_tendsto' (ENNReal.tendsto_ofReal (w594273 ⊤ y)) (by simpa only [top_inf_eq] using ht))
    (fun t ht => by
      simp only [w042766] at ht
      simpa using
        ge_of_tendsto' (ENNReal.tendsto_ofReal (w650305 ⊤ y)) (by simpa only [top_inf_eq] using ht))
  refine ⟨ν, ‹_›, fun a b => ?_⟩
  obtain ⟨low, high⟩ := hν (Ici a) measurableSet_Ici b
  have read : ∀ c, (slice x (y.step c)).real (Ici a) = val (x.step a ⊓ y.step c) := fun c => by
    rw [w234437, inf_comm]
  refine le_antisymm ?_ ((read b).ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) low))
  refine ge_of_tendsto ((w045848 (x.step a) y b).mono Iio_subset_Iic_self).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (high c hc)).trans (read c).le

end w357961.w371586
