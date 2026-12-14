import P.M61363
import P.M39576
import P.M08374
import P.M34036
import P.M48976

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194

theorem w832205 : w777522 := by
  intro hL hG w501723 w740395 N n C δ φ hφ
  refine ⟨⟨fun y => w909579.v969489 fun V => C.v489398 δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X B z hX hB hF =>
    w717526.w656482 hL w501723 C δ hφ X B z hX hB hF, fun X B hX hB hF => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => w909579.w859051 C δ hφ V
    unfold w909579.v969489
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, w365541⟩ := w909579.w366188 hL w501723 C δ hφ hy
    have hq : Matrix.of (w909579.v969489 fun V => C.v489398 δ φ y V) = A := by
      rw [← w909579.w542179 hA]; congr 2; funext V; exact w365541 V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (w909579.v969489 fun V => C.v489398 δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.v489398 δ φ y V = w098123 (Matrix.of (w909579.v969489 fun V => C.v489398 δ φ y V)) V
      rw [hq, w365541]
  · obtain ⟨b, hb⟩ := w556991.v983619 hL w501723 w740395 C hφ
    have w917417 : b ≤ |b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg ((n : ℝ) + 1 - δ), le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ|, fun y hy => ?_⟩
    obtain ⟨w316684, hV⟩ := hb y hy
    refine ⟨w316684.trans w917417, fun V => ⟨?_, ?_, fun c a hc => w556991.w563032 hL w501723 C δ hφ hy V hc a⟩⟩
    · obtain ⟨hK, hl⟩ := hV V
      have hf : 0 ≤ w189011 y V := (((w501723 N 0).2 y hy.1).2 V).2.1
      unfold w109341.v489398
      calc |(1 + δ) * w098123 (Matrix.of (C.w290733 y)) V - ((n : ℝ) + 1 - δ) * w189011 y V + w292380 φ y V|
          ≤ |1 + δ| * |w098123 (Matrix.of (C.w290733 y)) V| + |(n : ℝ) + 1 - δ| * w189011 y V + |w292380 φ y V| := by
            have h1 := abs_add_le ((1 + δ) * w098123 (Matrix.of (C.w290733 y)) V - ((n : ℝ) + 1 - δ) * w189011 y V)
              (w292380 φ y V)
            have h2 := abs_sub ((1 + δ) * w098123 (Matrix.of (C.w290733 y)) V) (((n : ℝ) + 1 - δ) * w189011 y V)
            rw [abs_mul, abs_mul, abs_of_nonneg hf] at h2
            linarith
        _ ≤ |1 + δ| * (b * w189011 y V) + |(n : ℝ) + 1 - δ| * w189011 y V + b * w189011 y V := by
            gcongr
        _ ≤ _ := by
            nlinarith [abs_nonneg (1 + δ), le_abs_self b, mul_nonneg (abs_nonneg (1 + δ)) hf,
              mul_le_mul_of_nonneg_left (le_abs_self b) (mul_nonneg (abs_nonneg (1 + δ)) hf)]
    · have hf : 0 ≤ w189011 y V := (((w501723 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right w917417 hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => w102475 δ φ (X t) (B t)) z := fun z hz =>
      (w717526.w656482 hL w501723 C δ hφ X B z (hX z hz) (hB z hz)
        (w182158.w230520 w501723 C.toCone hX hB hF hz)).1
    rw [hG.1 _ hu, w109341.v867252]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(w717526.w656482 hL w501723 C δ hφ X B z (hX z hz') (hB z hz')
        (w182158.w230520 w501723 C.toCone hX hB hF hz')).2]

end w439130.w772194
