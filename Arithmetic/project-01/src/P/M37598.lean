import P.M98322
import P.M73876
import P.M39692
import P.M98416
import P.M85828
import P.M22764
import P.M07366
import P.M28956
import P.M78725
import P.M16823
import P.M30166
import P.M55185

noncomputable section

open MeasureTheory Metric Set

namespace w439130.w772194.v795747

open w834107

variable {N : ℕ}

private theorem w993331 (X : ℂ → v506607 N) : 0 ≤ w075430 X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem w625952 : w887991 := by
  intro hL hG w501723 w740395 w712974 w862032 hPL _ w336452 N n C δ φ hφ
  obtain ⟨h, hc⟩ := w336452 N n C δ φ hφ
  obtain ⟨β, w195375, hβ⟩ := w582739.w572853 w501723 w740395 w862032 hc
  obtain ⟨A₀, hA₀⟩ := w880490.w144360 w740395 C.toCone C.field h
  obtain ⟨A₁, hA₁⟩ := w214748.w473458 hL C.field C.degrees.1 h w195375
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := w503057.w396769 hL hG C.toPair h β T
  refine ⟨T', fun X c L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := w133504.w944195 w740395 hc hX
  obtain ⟨U, w662262, w557112, w959747⟩ := w712974 n (w364656 C.value h L X) han
    fun z hz => hpd z (sphere_subset_closedBall hz)
  obtain ⟨hbasis, w645889⟩ := w579549.w565338 hPL hc hX hX1 w557112 w959747
  have hcmp := w160431.w911482 hL hG w501723 hβ hX hX1 hpd w662262 w557112 w959747
  refine ⟨w291105 U c, hT' X c L U hX hX1 w662262 w959747 hcmp, hbasis, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := w645889 z hz
    refine ⟨h1, ?_, h2⟩
    rw [w991441.w219326 hPL hX (sphere_subset_closedBall hz) (w959747 z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1 (hX1 z hz)).trans (le_max_left _ _)
  · have w399561 := w254185.w846535 hL hG w501723 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1) hX1
    refine (w681939.w003306 hG h hX w662262
      (fun z hz => w991441.w088494 hPL hX (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        w991441.w219326 hPL hX (sphere_subset_closedBall hz) (w959747 z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1, w399561 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [w993331 X])

end w439130.w772194.v795747
