import P.M98322
import P.M54754
import P.M72316
import P.M06713
import P.M52068

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747

private lemma w840538 {a κ q f l b : ℝ} (hf : 0 ≤ f) (hq : |q| ≤ b * f) (hl : |l| ≤ b * f) :
    |a * q - κ * f + l| ≤ (|b| + |a| * |b| + |κ|) * f := by
  have hb : b * f ≤ |b| * f := mul_le_mul_of_nonneg_right (le_abs_self b) hf
  have h1 : |a * q| ≤ |a| * (|b| * f) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq.trans hb) (abs_nonneg a)
  have h2 : |κ * f| = |κ| * f := by rw [abs_mul, abs_of_nonneg hf]
  calc |a * q - κ * f + l| ≤ |a * q| + |κ * f| + |l| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ |a| * (|b| * f) + |κ| * f + |b| * f := by rw [h2]; linarith
    _ = _ := by ring

theorem w832205 : w777522 := by
  intro hL hG w501723 w740395 N n C δ φ hφ
  refine ⟨⟨fun y => w797929.v969489 fun V => C.v489398 δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X c z hX hc hB =>
    w314357.w656482 hL w501723 C δ hφ X c z hX hc hB, fun X c hX hc hB => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => w797929.w859051 C δ hφ V
    unfold w797929.v969489
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, w365541⟩ := w797929.w366188 hL w501723 C δ hφ hy
    have hq : Matrix.of (w797929.v969489 fun V => C.v489398 δ φ y V) = A := by
      rw [← w797929.w542179 hA]; congr 2; funext V; exact w365541 V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (w797929.v969489 fun V => C.v489398 δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.v489398 δ φ y V = w098123 (Matrix.of (w797929.v969489 fun V => C.v489398 δ φ y V)) V
      rw [hq, w365541]
  · obtain ⟨b, hb⟩ := w311076.v983619 hL w501723 w740395 C hφ
    set κ : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ
    have w917417 : b ≤ |b| + |1 + δ| * |b| + |κ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg κ, le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |κ|, fun y hy => ?_⟩
    obtain ⟨w316684, hV⟩ := hb y hy
    refine ⟨w316684.trans w917417, fun V => ⟨?_, ?_, fun c a hc => w311076.w563032 hL w501723 C δ hφ hy V hc a⟩⟩
    · have hf : 0 ≤ w189011 y V := (((w501723 N 0).2 y hy.1).2 V).2.1
      exact w840538 hf (hV V).1 (hV V).2
    · have hf : 0 ≤ w189011 y V := (((w501723 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right w917417 hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => C.w102475 δ φ (X t) (c t)) z := fun z hz =>
      (w314357.w656482 hL w501723 C δ hφ X c z (hX z hz) (hc z hz)
        (w626025.w643126 w501723 C.toPair hX hc hB hz)).1
    rw [hG.1 _ hu, w109341.v867252]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(w314357.w656482 hL w501723 C δ hφ X c z (hX z hz') (hc z hz')
        (w626025.w643126 w501723 C.toPair hX hc hB hz')).2]

end w439130.w772194.v795747
