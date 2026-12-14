import P.M87128

namespace w439130.w276051.w991617

open w439130.V.w618655 w439130.w611278

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : w767388 H)
include h

theorem w791958 (hx : x ≤ H^[n] b) :
    w581128 x ≤ H^[n + 16] b := by
  unfold w581128
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply h.v049081

theorem w683523 (hx : x ≤ H^[n] b) :
    w025987 x ≤ H^[n + 6] b := by
  unfold w025987
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w533045 (hx : x ≤ H^[n] b) :
    w435820 x ≤ H^[n + 11] b := by
  unfold w435820
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w683523 h
    | apply h.v707039

theorem w457616 (hx : x ≤ H^[n] b) :
    w638075 x ≤ H^[n + 8] b := by
  unfold w638075
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w005115 (hx : x ≤ H^[n] b) :
    w678226 x ≤ H^[n + 6] b := by
  unfold w678226
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w092726 (hx : x ≤ H^[n] b) :
    w121885 x ≤ H^[n + 9] b := by
  unfold w121885
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply h.v049081

theorem w998093 (hx : x ≤ H^[n] b) :
    w402117 x ≤ H^[n + 8] b := by
  unfold w402117
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply h.v049081

theorem w595116 (hx : x ≤ H^[n] b) :
    w318287 x ≤ H^[n + 14] b := by
  unfold w318287
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w998093 h
    | apply h.v707039 | apply h.v904578 | apply h.v049081

theorem w481477 (hx : x ≤ H^[n] b) :
    w593693 x ≤ H^[n + 25] b := by
  unfold w593693
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w595116 h
    | apply h.v707039 | apply h.v904578 | apply h.v049081

theorem w806918 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (w573381 : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) (hq : q ≤ H^[n] b) (hr : r ≤ H^[n] b) (hs : s ≤ H^[n] b)
    (ht : t ≤ H^[n] b) :
    w171150.w987286 x y z u v w p q r s t ≤ H^[n + 59] b := by
  unfold w171150.w987286
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w014367 {FP : ℕ → ℕ} (w190408 : w584747 H b 14 FP) {w920562 : ℕ → ℕ} (w768197 : w584747 H b 11 w920562) {w851296 : ℕ → ℕ}
    (w707145 : w584747 H b 9 w851296) {w326116 : ℕ → ℕ} (w204204 : w584747 H b 12 w326116) {w406886 : ℕ → ℕ} (w184031 : w584747 H b 28 w406886)
    (hx : x ≤ H^[n] b) :
    w171150.bound FP w920562 w851296 w326116 w406886 x ≤ H^[n + 146] b := by
  unfold w171150.bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w190408 | apply w768197 | apply w707145
    | apply w204204 | apply w184031 | apply w806918 h | apply h.v707039 | apply h.v904578 | apply h.v049081

theorem w254972 (hx : x ≤ H^[n] b) :
    w276413 x ≤ H^[n + 6] b := by
  unfold w276413
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w909097 (hx : x ≤ H^[n] b) :
    w054111 x ≤ H^[n + 14] b := by
  unfold w054111
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w338419 {F : ℕ → ℕ} (hF : w584747 H b 9 F) {F' : ℕ → ℕ} (hF' : w584747 H b 17 F')
    (hx : x ≤ H^[n] b) :
    w353184 F F' x ≤ H^[n + 48] b := by
  unfold w353184
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hF | apply hF' | apply h.v707039
    | apply h.v904578

theorem w128545 (hx : x ≤ H^[n] b) :
    w335372 x ≤ H^[n + 6] b := by
  unfold w335372
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply h.v049081

theorem w567848 (hx : x ≤ H^[n] b) :
    w794263 x ≤ H^[n + 13] b := by
  unfold w794263
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w128545 h
    | apply h.v707039 | apply h.v904578

theorem w113834 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w474385 x y ≤ H^[n + 15] b := by
  unfold w474385
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w303936 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w581853 x y ≤ H^[n + 33] b := by
  unfold w581853
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply w567848 h | apply w113834 h | apply h.v707039

theorem w401267 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w942717 x y ≤ H^[n + 41] b := by
  unfold w942717
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w303936 h
    | apply h.v707039 | apply h.v904578

theorem w460049 (hx : x ≤ H^[n] b) :
    w908865 x ≤ H^[n + 7] b := by
  unfold w908865
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v904578 | apply h.v049081
    | apply h.v435866 | apply v796781 | apply v463046

theorem w215241 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w448064 x y ≤ H^[n + 6] b := by
  unfold w448064
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w040403 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    w521757 x y z ≤ H^[n + 13] b := by
  unfold w521757
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w215241 h
    | apply h.v707039 | apply h.v904578

theorem w575898 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    w730609 x y z ≤ H^[n + 19] b := by
  unfold w730609
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w040403 h
    | apply h.v707039 | apply h.v904578

theorem w632388 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    w095678 x y z ≤ H^[n + 30] b := by
  unfold w095678
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w575898 h
    | apply h.v707039 | apply h.v904578 | apply h.v049081

theorem w310709 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    w691246 x y z ≤ H^[n + 43] b := by
  unfold w691246
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w632388 h
    | apply w215241 h | apply h.v707039 | apply h.v904578

theorem w489736 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    w830195 x y z u ≤ H^[n + 87] b := by
  unfold w830195
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w310709 h
    | apply w632388 h | apply w215241 h | apply h.v707039 | apply h.v904578

theorem w004473 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (w573381 : v ≤ H^[n] b) :
    w997889 x y z u v ≤ H^[n + 178] b := by
  unfold w997889
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w215241 h
    | apply w040403 h | apply w575898 h | apply w310709 h
    | apply w489736 h | apply h.v707039 | apply h.v904578

theorem w997116 (hx : x ≤ H^[n] b) :
    w833565 x ≤ H^[n + 24] b := by
  unfold w833565
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w683523 h
    | apply h.v707039 | apply h.v904578 | apply h.v049081 | apply h.v435866 | apply v796781 | apply v463046

theorem w843132 (hx : x ≤ H^[n] b) :
    w756262 x ≤ H^[n + 7] b := by
  unfold w756262
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w460147 (hx : x ≤ H^[n] b) :
    w877332 x ≤ H^[n + 9] b := by
  unfold w877332
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply h.v049081 | apply h.v435866

theorem w076432 (hx : x ≤ H^[n] b) :
    w382128 x ≤ H^[n + 41] b := by
  unfold w382128
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w460147 h
    | apply h.v707039 | apply h.v904578 | apply h.v049081

theorem w280646 {F : ℕ → ℕ} (hF : w584747 H b 17 F) (hx : x ≤ H^[n] b) :
    w652769 F x ≤ H^[n + 27] b := by
  unfold w652769
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hF | apply h.v707039
    | apply h.v904578

theorem w509058 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w154639 (x, y) ≤ H^[n + 29] b := by
  unfold w154639
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w864468 {FC : ℕ → ℕ} (w807590 : w584747 H b 17 FC) (hx : x ≤ H^[n] b) :
    w667287 FC x ≤ H^[n + 30] b := by
  unfold w667287
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w807590 | apply h.v707039
    | apply h.v904578

theorem w225546 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w028481 x y ≤ H^[n + 15] b := by
  unfold w028481
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578

theorem w147670 {F : ℕ → ℕ} (hF : w584747 H b 281 F) (hx : x ≤ H^[n] b) :
    w812974 F x ≤ H^[n + 284] b := by
  unfold w812974
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hF | apply max_le

theorem w577432 {w620216 : ℕ → ℕ} (w023467 : w584747 H b 19 w620216) {F₁ : ℕ → ℕ} (hF₁ : w584747 H b 149 F₁)
    {F₂ : ℕ → ℕ} (hF₂ : w584747 H b 51 F₂) {F₃ : ℕ → ℕ} (w176862 : w584747 H b 58 F₃) {c₀ : ℕ → ℕ}
    (hc₀ : w584747 H b 10 c₀) {F₄ : ℕ → ℕ} (w893911 : w584747 H b 278 F₄) {w161309 : ℕ → ℕ} (w772557 : w584747 H b 30 w161309)
    {w145493 : ℕ → ℕ} (w349215 : w584747 H b 46 w145493) {w850765 : ℕ → ℕ → ℕ} (w371094 : w532188 H b 33 w850765) {w959162 : ℕ → ℕ → ℕ}
    (w560046 : w532188 H b 18 w959162) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    w952845 w620216 F₁ F₂ F₃ c₀ F₄ w161309 w145493 w850765 w959162 x y z ≤ H^[n + 1677] b := by
  unfold w952845
  dsimp only
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w023467
    | apply hF₁ | apply hF₂ | apply w176862 | apply hc₀ | apply w893911 | apply w772557 | apply w349215 | apply w371094 | apply w560046
    | apply w147670 h | apply h.v707039 | apply h.v904578 | apply max_le

theorem w141506 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    w588274 x y z u ≤ H^[n + 1680] b := by
  unfold w588274
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply w577432 h
    | apply w791958 h | apply w014367 h | apply w533045 h
    | apply w457616 h | apply w005115 h
    | apply w092726 h | apply w481477 h
    | apply w338419 h | apply w254972 h
    | apply w909097 h | apply w401267 h | apply w460049 h
    | apply w004473 h | apply w997116 h | apply w843132 h
    | apply w076432 h | apply w280646 h | apply w509058 h
    | apply w864468 h | apply w225546 h

theorem w452086 {J₀ : ℕ → ℕ → ℕ} (hJ₀ : w532188 H b 1182 J₀) {F : ℕ → ℕ → ℕ → ℕ} (hF : w434594 H b 143 F)
    {a' : ℕ → ℕ → ℕ} (ha' : w532188 H b 39 a') {p₀ : ℕ → ℕ → ℕ} (hp₀ : w532188 H b 3 p₀) {a₁ : ℕ → ℕ}
    (ha₁ : w584747 H b 5 a₁) {w873598 : ℕ → ℕ → ℕ → ℕ → ℕ} (w039145 : w645740 H b 1683 w873598) {w609625 : ℕ → ℕ}
    (hFc : w584747 H b 19 w609625) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    w732099 J₀ F a' p₀ a₁ w873598 w609625 x y z ≤ H^[n + 3107] b := by
  unfold w732099
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hJ₀ | apply hF | apply ha'
    | apply hp₀ | apply ha₁ | apply w039145 | apply hFc | apply h.v707039 | apply h.v904578

theorem w115045 {B : ℕ → ℕ} (hB : w584747 H b 4 B) {G : ℕ → ℕ} (hG : w584747 H b 4 G) {G₁ : ℕ → ℕ}
    (hG₁ : w584747 H b 4 G₁) {G₂ : ℕ → ℕ} (hG₂ : w584747 H b 4 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b)
    (hz : z ≤ H^[n] b) :
    w653052 B G G₁ G₂ x y z ≤ H^[n + 3110] b := by
  unfold w653052
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hB
    | apply hG | apply hG₁ | apply hG₂ | apply w452086 h | apply w033941 h
    | apply w135480 h | apply w884056 h | apply w141506 h
    | apply w791958 h | apply h.v707039 | apply h.v904578

theorem w422686 {G : ℕ → ℕ} (hG : w584747 H b 7 G) {F : ℕ → ℕ} (hF : w584747 H b 8 F) {C : ℕ → ℕ → ℕ → ℕ}
    (hC : w434594 H b 3113 C) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    w555207 G F C x y z u ≤ H^[n + 3154] b := by
  unfold w555207
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hG | apply hF | apply hC
    | apply h.v707039 | apply h.v904578

theorem w636940 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w205819 x y ≤ H^[n + 7] b := by
  unfold w205819
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply v796781

theorem w387894 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w130347 x y ≤ H^[n + 9] b := by
  unfold w130347
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply v796781

theorem w908256 {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : w645740 H b 218 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (w157252 : w645740 H b 3160 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    w098160 C₁ C₈ x y z u ≤ H^[n + 3400] b := by
  unfold w098160
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hC₁ | apply w157252
    | apply w636940 h | apply w387894 h | apply h.v707039 | apply h.v904578

theorem w521158 {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : w645740 H b 215 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (w157252 : w645740 H b 3157 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    w919372 C₁ C₈ x y z u ≤ H^[n + 6803] b := by
  unfold w919372
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hC₁
    | apply w157252 | apply w908256 h

theorem w322276 {M₁ : ℕ → ℕ → ℕ} (hM₁ : w532188 H b 71 M₁) {M₂ : ℕ → ℕ} (hM₂ : w584747 H b 6 M₂)
    {w461580 : ℕ → ℕ} (w214118 : w584747 H b 208 w461580) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w225381 M₁ M₂ w461580 x y ≤ H^[n + 299] b := by
  unfold w225381
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hM₁ | apply hM₂ | apply w214118 | apply w387894 h | apply h.v904578

theorem w394722 {M₁ : ℕ → ℕ → ℕ} (hM₁ : w532188 H b 68 M₁) {M₂ : ℕ → ℕ} (hM₂ : w584747 H b 3 M₂) {w461580 : ℕ → ℕ}
    (w214118 : w584747 H b 205 w461580) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w911269 M₁ M₂ w461580 x y ≤ H^[n + 601] b := by
  unfold w911269
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply hM₁
    | apply hM₂ | apply w214118 | apply w322276 h

end w439130.w276051.w991617
