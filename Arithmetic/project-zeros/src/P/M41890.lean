module

public import P.M57983

@[expose] public section

noncomputable section

namespace w920300.v307400.w501400

open w883580 w357961 w357961.w080701 w357961.w903466

theorem w490766 (w : w883580.w178017) {x x' : w.A.M.F} {R R' B B' e e' δ S K ε b : ℝ}
    (hx : w.v090508 x R B e) (hx' : w.v090508 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S)
    (hS' : R' + 2 * δ ≤ S) (hK : 0 < K) (ω : v052466)
    (h : ω.w953472 ε fun P => b ≤ w530770 (w.A.w420401 P x) (w.A.w420401 P x')) (w316566 : ε < 1)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - ((w225675 x + w225675 x') * (2 * (e + e' + 4 * δ) + √(8 * S * K)) +
      (2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ w530770 x x' := by
  have he : 0 ≤ e := by obtain ⟨y, -, hy⟩ := hx; exact dist_nonneg.trans hy
  have w681963 : 0 ≤ e' := by obtain ⟨y, -, hy⟩ := hx'; exact dist_nonneg.trans hy
  have hn := w603083 x
  have hn' := w603083 x'
  set A := w225675 x ^ 2 + w225675 x' ^ 2 with hA
  obtain ⟨P, -, hP⟩ := v052466.w953472.exists ω h w316566
  have w203463 : 2 * b ≤ A := by
    have h1 := le_abs_self (w530770 (w.A.w420401 P x) (w.A.w420401 P x'))
    have h2 := w248048 (w.A.w420401 P x) (w.A.w420401 P x')
    rw [v746865.w466093, v746865.w466093] at h2
    nlinarith [sq_nonneg (w225675 x - w225675 x')]
  set η := min (√(A - 2 * b)) (w225675 x + w225675 x') with hη
  have w458178 : 0 ≤ η := le_min (Real.sqrt_nonneg _) (by linarith)
  have w033926 : η ^ 2 ≤ A - 2 * b := by
    have h1 : η ≤ √(A - 2 * b) := min_le_left _ _
    have h2 := pow_le_pow_left₀ w458178 h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have w799847 : η ≤ w225675 x + w225675 x' := min_le_right _ _
  have w418967 : ω.w953472 ε fun P => dist (w.A.w420401 P x) (w.A.w420401 P x') ≤ η := by
    refine v052466.w953472.mono ω h le_rfl ?_
    intro Q _ hQ
    refine le_min ?_ ?_
    · apply Real.le_sqrt_of_sq_le
      rw [v758105, v746865.w466093, v746865.w466093]
      linarith
    · have := dist_triangle (w.A.w420401 Q x) 0 (w.A.w420401 Q x')
      have e1 : dist (w.A.w420401 Q x) 0 = w225675 x := by
        rw [← v746865.w466093 Q x]; rfl
      have e2 : dist 0 (w.A.w420401 Q x') = w225675 x' := by
        rw [dist_comm, ← v746865.w466093 Q x']; rfl
      linarith
  have hd := w.w761885 hx hx' hδ hS hS' hK ω w418967 hε
  set w465394 := 2 * (e + e' + 4 * δ) + √(8 * S * K) with w076856
  have w555326 : 0 ≤ w465394 := by have := Real.sqrt_nonneg (8 * S * K); linarith
  have w579870 := dist_nonneg (x := x) (y := x')
  have hd' : dist x x' ≤ η + w465394 := by rw [w076856]; linarith [hd]
  have w502324 : dist x x' ^ 2 ≤ (η + w465394) ^ 2 := pow_le_pow_left₀ w579870 hd' 2
  have hip : dist x x' ^ 2 = A - 2 * w530770 x x' := by rw [v758105]
  have w168253 : η * w465394 ≤ (w225675 x + w225675 x') * w465394 := mul_le_mul_of_nonneg_right w799847 w555326
  nlinarith

end w920300.v307400.w501400
