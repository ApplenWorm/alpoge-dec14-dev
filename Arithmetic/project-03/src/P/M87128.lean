import P.M05467
import P.M61879

namespace w439130.w276051.w991617

open w439130.V.w618655 w439130.w611278

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : w767388 H)
include h

theorem w953353 (hx : x ≤ H^[n] b) :
    w041511 x ≤ H^[n + 5] b := by
  unfold w041511
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v049081

theorem w474240 {G : ℕ → ℕ} (hG : w584747 H b 13 G) (hx : x ≤ H^[n] b) :
    w008721 G x ≤ H^[n + 18] b := by
  unfold w008721
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hG | apply h.v707039
    | apply h.v904578

theorem w448514 (hx : x ≤ H^[n] b) :
    w988167 x ≤ H^[n + 6] b := by
  unfold w988167
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply h.v049081

theorem w117387 (hx : x ≤ H^[n] b) :
    w310269 x ≤ H^[n + 7] b := by
  unfold w310269
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w060969 {G₁ : ℕ → ℕ} (hG₁ : w584747 H b 10 G₁) {G₂ : ℕ → ℕ} (hG₂ : w584747 H b 10 G₂) {T : ℕ → ℕ}
    (hT : w584747 H b 21 T) (hx : x ≤ H^[n] b) :
    w969047 G₁ G₂ T x ≤ H^[n + 145] b := by
  unfold w969047
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hG₁ | apply hG₂ | apply hT
    | apply w448514 h | apply w117387 h | apply h.v707039 | apply h.v904578 | apply h.v049081

theorem w190755 (hx : x ≤ H^[n] b) :
    w948098 x ≤ H^[n + 6] b := by
  unfold w948098
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply h.v049081

theorem w116296 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w345505 x y ≤ H^[n + 12] b := by
  unfold w345505
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w190755 h
    | apply h.v707039 | apply h.v904578

theorem w158338 {T : ℕ → ℕ} (hT : w584747 H b 21 T) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w549131 T x y ≤ H^[n + 39] b := by
  unfold w549131
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hT
    | apply w116296 h | apply h.v707039 | apply h.v904578

theorem w558794 {G : ℕ → ℕ} (hG : w584747 H b 13 G) (hx : x ≤ H^[n] b) :
    w602341 G x ≤ H^[n + 34] b := by
  unfold w602341
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hG | apply h.v707039
    | apply h.v904578

theorem w976277 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w012433 x y ≤ H^[n + 29] b := by
  unfold w012433
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w190755 h
    | apply w116296 h | apply h.v707039 | apply h.v904578

theorem w123285 {T : ℕ → ℕ} (hT : w584747 H b 21 T) {C : ℕ → ℕ} (hC : w584747 H b 37 C)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w360374 T C x y ≤ H^[n + 109] b := by
  unfold w360374
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hT | apply hC
    | apply w976277 h | apply w116296 h | apply h.v707039 | apply h.v904578

theorem w875751 (hx : x ≤ H^[n] b) :
    w826469 x ≤ H^[n + 6] b := by
  unfold w826469
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w195782 (hx : x ≤ H^[n] b) :
    w293401 x ≤ H^[n + 19] b := by
  unfold w293401
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w875751 h
    | apply h.v707039 | apply h.v904578

theorem w710667 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w513131 x y ≤ H^[n + 27] b := by
  unfold w513131
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w195782 h
    | apply h.v707039 | apply h.v904578

theorem w669901 {T : ℕ → ℕ → ℕ} (hT : w532188 H b 51 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : w532188 H b 121 k₁)
    (hx : x ≤ H^[n] b) :
    w761403 T k₁ x ≤ H^[n + 180] b := by
  unfold w761403
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hT | apply hk₁ | apply h.v707039

theorem w357512 {C₀ : ℕ → ℕ} (hC₀ : w584747 H b 28 C₀) {T : ℕ → ℕ → ℕ} (hT : w532188 H b 48 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : w532188 H b 118 k₁) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w254311 C₀ T k₁ x y ≤ H^[n + 215] b := by
  unfold w254311
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hC₀
    | apply hT | apply hk₁ | apply w669901 h | apply h.v707039 | apply h.v904578

theorem w669126 {T : ℕ → ℕ → ℕ} (hT : w532188 H b 45 T) {k₁ : ℕ → ℕ → ℕ} (hk₁ : w532188 H b 115 k₁)
    {p₀ : ℕ → ℕ → ℕ} (hp₀ : w532188 H b 6 p₀) {C₀ : ℕ → ℕ} (hC₀ : w584747 H b 25 C₀) {p₁ : ℕ → ℕ}
    (hp₁ : w584747 H b 6 p₁) {k' : ℕ → ℕ → ℕ} (hk' : w532188 H b 33 k') (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w430535 T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 846] b := by
  unfold w430535
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hT
    | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply w669901 h
    | apply w357512 h | apply h.v707039 | apply h.v904578

theorem w275679 {B : ℕ → ℕ} (hB : w584747 H b 13 B) {T : ℕ → ℕ → ℕ} (hT : w532188 H b 42 T)
    {k₁ : ℕ → ℕ → ℕ} (hk₁ : w532188 H b 112 k₁) {p₀ : ℕ → ℕ → ℕ} (hp₀ : w532188 H b 3 p₀) {C₀ : ℕ → ℕ}
    (hC₀ : w584747 H b 22 C₀) {p₁ : ℕ → ℕ} (hp₁ : w584747 H b 3 p₁) {k' : ℕ → ℕ → ℕ} (hk' : w532188 H b 30 k')
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w796410 B T k₁ p₀ C₀ p₁ k' x y ≤ H^[n + 865] b := by
  unfold w796410
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hB
    | apply hT | apply hk₁ | apply hp₀ | apply hC₀ | apply hp₁ | apply hk' | apply w669126 h
    | apply h.v707039 | apply h.v904578

theorem w923570 {B : ℕ → ℕ} (hB : w584747 H b 10 B) {G : ℕ → ℕ} (hG : w584747 H b 10 G)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w743582 B G x y ≤ H^[n + 868] b := by
  unfold w743582
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hB
    | apply hG | apply w275679 h | apply w158338 h
    | apply w474240 h | apply w123285 h | apply w558794 h
    | apply w195782 h | apply w710667 h

theorem w692224 {w517287 : ℕ → ℕ} (w112793 : w584747 H b 148 w517287) {J₀ : ℕ → ℕ → ℕ} (hJ₀ : w532188 H b 871 J₀)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w102716 w517287 J₀ x y ≤ H^[n + 1176] b := by
  unfold w102716
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w112793 | apply hJ₀ | apply h.v707039
    | apply h.v904578 | apply h.v049081

theorem w033941 {B : ℕ → ℕ} (hB : w584747 H b 7 B) {G : ℕ → ℕ} (hG : w584747 H b 7 G)
    {G₁ : ℕ → ℕ} (hG₁ : w584747 H b 7 G₁) {G₂ : ℕ → ℕ} (hG₂ : w584747 H b 7 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w895797 B G G₁ G₂ x y ≤ H^[n + 1179] b := by
  unfold w895797
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply hB | apply hG | apply hG₁ | apply hG₂
    | apply w692224 h | apply w060969 h | apply w474240 h
    | apply w923570 h

theorem w135480 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    w729953 x y z ≤ H^[n + 140] b := by
  have step : ∀ c, w579509 c ≤ H^[6] c := fun c => by
    have hc : c ≤ H^[0] c := le_rfl
    unfold w579509
    repeat' with_reducible first
      | exact h.up hc (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
      | apply h.v049081
  refine h.up (h.w598163 6 (i := n + 5) (n := 20) (x := fun j => w579509^[j] (x + y + z + 2)) ?_ fun j _ => ?_)
    (by omega)
  · exact h.v707039 (h.up (h.v707039 (h.v707039 hx hy) (h.up hz (by omega))) (by omega))
      (w574652 h (by decide) (by omega))
  · rw [Function.iterate_succ_apply']
    exact step _

theorem w236446 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (w573381 : v ≤ H^[n] b) :
    w921811 x y z u v ≤ H^[n + 31] b := by
  unfold w921811
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w884056 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w152490 x y ≤ H^[n + 36] b := by
  unfold w152490
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w236446 h
    | apply h.v904578

end w439130.w276051.w991617
