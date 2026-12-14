import P.M61363
import P.M73561
import P.M25726
import P.M55185
import P.M48417
import P.M16823
import P.M90815
import P.M97333
import P.M30166
import P.M37545

noncomputable section

open MeasureTheory Metric Set

namespace w439130.w772194

open w782822 w243892 w123129 w880490 w813392 w306359 w214748
  w191466 w443574 w439481 w254185

private theorem w993331 {N : ℕ} (X : ℂ → v506607 N) : 0 ≤ w075430 X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem w112283 : w171903 := by
  intro hL hG w501723 w740395 _ w712974 w336452 w862032 N n C δ φ hφ
  obtain ⟨R, e, σ, c, hc⟩ := w336452 N n C δ φ hφ
  obtain ⟨β, w195375, hβ⟩ := w572853 w501723 w740395 w862032 hc
  obtain ⟨A₀, hA₀⟩ := w144360 w740395 C.toCone σ c
  obtain ⟨A₁, hA₁⟩ := w473458 hL σ hc.1 c w195375
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := w262132 (C := C.toCone) hL hG σ c β T
  refine ⟨T', fun X B L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := w092635 hc hX hX1
  obtain ⟨U, w662262, w557112, w959747⟩ := w712974 n (w364656 σ c L X) han hpd
  obtain ⟨hframe, w645889⟩ := w733099 w740395 hc hX hX1 w662262 w557112 w959747
  have hσ := w073298 w740395 hc
  have hcmp := w911482 (C := C.toCone) hL hG w501723 hβ hX hX1
    (fun z hz => w892999 w740395 hc hX hz) w662262 w557112 w959747
  refine ⟨w482464 U B, hT' X B L U hX hX1 w662262 w959747 hcmp, hframe, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := w645889 z hz
    refine ⟨h1, ?_, h2⟩
    rw [w219326 c hσ w740395 hX.1 (sphere_subset_closedBall hz) (w959747 z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1.1 (hX1 z hz)).trans (le_max_left _ _)
  · have w399561 := w846535 hL hG w501723 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1.1) hX1
    refine (w003306 hG c hX w662262
      (fun z hz => w088494 c hσ w740395 hX.1 (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        w219326 c hσ w740395 hX.1 (sphere_subset_closedBall hz) (w959747 z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1.1, w399561 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [w993331 X])

end w439130.w772194
