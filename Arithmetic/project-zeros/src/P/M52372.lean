module

public import P.M97387
public import P.M99878

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field
open scoped NNReal NumberField

theorem w199992 {𝔏 : Type*} [w694147 𝔏] (A : ℝ≥0) (x : w560912 𝔏) : w032032 (x.v311397 A) A := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [w560912.w664324, if_pos le_rfl]
  · have hA : (0 : ℝ) ≤ A := NNReal.coe_nonneg A
    have h1 : ¬ a ≤ -(A : ℝ) := fun h => by linarith
    rw [w560912.w664324, if_neg h1, if_neg (not_le.2 ha)]

namespace w804232

open MeasureTheory

theorem w001038 {A s t : ℝ} (ht : |t| ≤ A) : (max (|s| - A) 0) ^ 2 ≤ (s - t) ^ 2 := by
  have h1 : max (|s| - A) 0 ≤ |s - t| :=
    max_le (by have := abs_sub_abs_le_abs_sub s t; linarith) (abs_nonneg _)
  have h2 : 0 ≤ max (|s| - A) 0 := le_max_right _ _
  calc (max (|s| - A) 0) ^ 2 ≤ |s - t| ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ = (s - t) ^ 2 := sq_abs _

theorem w733195 {𝔏 : Type*} [w694147 𝔏] {A : ℝ≥0} {z : w560912 𝔏} (hz : w032032 z A) :
    ∀ᵐ t ∂z.v008408, |t| ≤ (A : ℝ) := by
  have w800715 : z.v008408 (Set.Iio (-(A : ℝ))) = 0 := by
    have h := w560912.w600026 z (-(A : ℝ))
    rw [hz.1] at h
    have h0 : z.v008408.real (Set.Iio (-(A : ℝ))) = 0 := by rw [h]; simp [v296260]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have w539582 : z.v008408 (Set.Ioi (A : ℝ)) = 0 := by
    have hU : Set.Ioi (A : ℝ) = ⋃ n : ℕ, Set.Ici ((A : ℝ) + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    refine measure_iUnion_null fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h := w560912.w212221 z ((A : ℝ) + 1 / ((n : ℝ) + 1))
    rw [hz.2 _ (by linarith), w694147.val_bot] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  have w532567 : z.v008408 (Set.Iio (-(A : ℝ)) ∪ Set.Ioi (A : ℝ)) = 0 := measure_union_null w800715 w539582
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun t ht => ?_) w532567
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h | h
  · exact Or.inr h
  · exact Or.inl (by simp only [Set.mem_Iio]; linarith)

end w804232

open w804232 MeasureTheory in
theorem w851739 {𝔏 : Type*} [w694147 𝔏] (A : ℝ≥0) (x z : w560912 𝔏) (hz : w032032 z A) :
    dist x (x.v311397 A) ≤ dist x z := by
  have hae : ∀ᵐ p ∂w560912.w663959 x z, |p.2| ≤ (A : ℝ) := by
    have h := w733195 hz
    rw [← w560912.w362420 x z] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (w560912.w663959 x z) :=
    ((w560912.w317781 x z).sub (w560912.w039952 x z)).integrable_sq
  have hc : Continuous fun a : ℝ => (max (|a| - (A : ℝ)) 0) ^ 2 := by fun_prop
  have key : dist x (x.v311397 A) ^ 2 ≤ dist x z ^ 2 := by
    rw [w560912.w387374 A x, w560912.w375710 x z, ← w560912.w687610 x z,
      integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
    refine integral_mono_ae ?_ hint (hae.mono fun p hp => w001038 hp)
    refine hint.mono' (hc.comp continuous_fst).aestronglyMeasurable (hae.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact w001038 hp
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 key

theorem w355429 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {I : Finset v642603}
    {x : h.W.M.F} (hx : w964890 I x) (A : ℝ≥0) : w964890 I (x.v311397 A) := by
  intro g I' hg hd
  have h1 := hx g I' hg hd
  rw [w058570.v050755] at h1 ⊢
  unfold w058570.v481252 at h1 ⊢
  rw [w322504.w612431, h1]

end w920300.w196431
