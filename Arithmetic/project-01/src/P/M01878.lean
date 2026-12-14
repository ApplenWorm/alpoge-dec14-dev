import P.M05467
import P.M72321
import P.M68816

namespace w439130.w276051.w991617

open w439130.V.w618655 w439130.w611278 w439130.w611278.v281166 w439130.w611278.w808686 w595962

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : w767388 H)
include h

theorem w087202 (hx : x ≤ H^[n] b) :
    w277889.w742928 x ≤ H^[n + 12] b := by
  unfold w277889.w742928
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply h.v049081

theorem w726569 (hx : x ≤ H^[n] b) :
    w277889.w035161 x ≤ H^[n + 18] b := by
  unfold w277889.w035161
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w087202 h
    | apply h.v707039 | apply h.v049081

theorem w296555 (hx : x ≤ H^[n] b) :
    w277889.w410792 x ≤ H^[n + 74] b := by
  unfold w277889.w410792
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w087202 h
    | apply w726569 h | apply h.v707039 | apply h.v904578 | apply h.v049081

theorem w570959 (hx : x ≤ H^[n] b) :
    w277889.w023460 x ≤ H^[n + 97] b := by
  unfold w277889.w023460
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply w726569 h | apply w296555 h | apply h.v707039
    | apply h.v904578

theorem w577265 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    w277889.w421983 x y z u ≤ H^[n + 12] b := by
  unfold w277889.w421983
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply h.v049081

theorem w930652 (hx : x ≤ H^[n] b) :
    w188319 x ≤ H^[n + 6] b := by
  unfold w188319
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply v463046

theorem w069159 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w683768 x y ≤ H^[n + 86] b := by
  unfold w683768
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w930652 h | apply h.v707039
    | apply h.v904578 | apply h.v049081 | apply h.v435866

theorem w108204 (hx : x ≤ H^[n] b) :
    w277345 x ≤ H^[n + 9] b := by
  unfold w277345
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply v463046

theorem w273530 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    w860485 x y z ≤ H^[n + 210] b := by
  unfold w860485
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w570959 h
    | apply w577265 h | apply w069159 h | apply w108204 h | apply h.v904578 | apply h.v049081

theorem w324654 (hx : x ≤ H^[n] b) :
    w493923 x ≤ H^[n + 8] b := by
  unfold w493923
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply h.v049081 | apply h.v435866

theorem w117155 (hx : x ≤ H^[n] b) :
    w867733 x ≤ H^[n + 44] b := by
  unfold w867733
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w324654 h
    | apply w930652 h | apply h.v707039 | apply h.v904578 | apply h.v049081 | apply h.v435866

theorem w715634 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w054315 x y ≤ H^[n + 63] b := by
  unfold w054315
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w117155 h
    | apply w930652 h | apply h.v707039 | apply h.v904578 | apply h.v049081 | apply h.v435866

theorem w215763 (hx : x ≤ H^[n] b) :
    w975791 x ≤ H^[n + 5] b := by
  unfold w975791
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply v463046

theorem w471968 (hx : x ≤ H^[n] b) :
    w586235 x ≤ H^[n + 26] b := by
  unfold w586235
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w215763 h | apply h.v707039
    | apply h.v904578 | apply h.v049081 | apply h.v435866

theorem w552999 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w019719 x y ≤ H^[n + 43] b := by
  unfold w019719
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w471968 h | apply h.v707039
    | apply h.v904578 | apply h.v049081

theorem w035772 (hx : x ≤ H^[n] b) :
    w600253 x ≤ H^[n + 16] b := by
  unfold w600253
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply h.v049081

theorem w501447 (hx : x ≤ H^[n] b) :
    w945527 x ≤ H^[n + 63] b := by
  unfold w945527
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w552999 h
    | apply w035772 h | apply h.v904578

theorem w944441 (hx : x ≤ H^[n] b) :
    w272443 x ≤ H^[n + 68] b := by
  unfold w272443
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w501447 h | apply h.v707039
    | apply h.v904578

theorem w240246 (hx : x ≤ H^[n] b) :
    w663125 x ≤ H^[n + 202] b := by
  unfold w663125
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w944441 h
    | apply w501447 h | apply h.v707039 | apply h.v904578

theorem w034432 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w355307 x y ≤ H^[n + 49] b := by
  unfold w355307
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w035772 h | apply h.v707039
    | apply h.v904578 | apply h.v049081

theorem w500888 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w948146 x y ≤ H^[n + 16] b := by
  unfold w948146
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v904578 | apply h.v049081
    | apply h.v435866

theorem w799601 (hx : x ≤ H^[n] b) :
    w957111 x ≤ H^[n + 5] b := by
  unfold w957111
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply h.v707039 | apply h.v904578
    | apply v463046

theorem w295584 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (w573381 : v ≤ H^[n] b) :
    w394733 x y z u v ≤ H^[n + 33] b := by
  unfold w394733
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w500888 h | apply w799601 h
    | apply h.v904578 | apply h.v049081

theorem w165801 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (w573381 : v ≤ H^[n] b) :
    w196472 x y z u v ≤ H^[n + 38] b := by
  unfold w196472
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w295584 h | apply h.v904578
    | apply v796781

theorem w778706 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (w573381 : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    w901838 x y z u v w p ≤ H^[n + 152] b := by
  unfold w901838
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w799601 h
    | apply w165801 h | apply h.v707039 | apply h.v904578 | apply h.v049081

theorem w435087 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (w573381 : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    w709602 x y z u v w p ≤ H^[n + 226] b := by
  unfold w709602
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w295584 h
    | apply w778706 h | apply h.v707039 | apply h.v904578 | apply h.v049081 | apply v796781

theorem w443411 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (w573381 : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    w131092 x y z u v w p ≤ H^[n + 326] b := by
  unfold w131092
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w165801 h
    | apply w799601 h | apply w435087 h | apply h.v707039 | apply h.v904578 | apply h.v049081

theorem w787648 (hx : x ≤ H^[n] b) :
    w111681 x ≤ H^[n + 12] b := by
  unfold w111681
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w799601 h | apply h.v707039
    | apply h.v904578

theorem w217698 (hx : x ≤ H^[n] b) :
    w448245 x ≤ H^[n + 41] b := by
  unfold w448245
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w799601 h | apply w787648 h
    | apply h.v707039 | apply h.v904578 | apply h.v049081 | apply h.v435866

theorem w990702 (hx : x ≤ H^[n] b) :
    w316664 x ≤ H^[n + 31] b := by
  unfold w316664
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w799601 h | apply w787648 h
    | apply h.v707039 | apply h.v904578

theorem w652372 (hx : x ≤ H^[n] b) :
    w511739 x ≤ H^[n + 16] b := by
  unfold w511739
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w799601 h | apply h.v707039
    | apply h.v904578 | apply h.v049081 | apply h.v435866

theorem w282725 (hx : x ≤ H^[n] b) :
    w632552 x ≤ H^[n + 12] b := by
  unfold w632552
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w799601 h | apply h.v707039
    | apply h.v904578

theorem w248741 {slope : ℕ → ℕ → ℕ} (w784412 : w532188 H b 55 slope) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    w442725 slope x y ≤ H^[n + 1656] b := by
  unfold w442725
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w784412 | apply w443411 h
    | apply w787648 h | apply w217698 h | apply w990702 h | apply w799601 h | apply w652372 h
    | apply w282725 h | apply h.v707039 | apply h.v904578 | apply h.v049081 | apply max_le

theorem w691272 {slope : ℕ → ℕ → ℕ} (w784412 : w532188 H b 52 slope) (hx : x ≤ H^[n] b) :
    w575119 slope x ≤ H^[n + 4992] b := by
  unfold w575119
  refine v812981 h 3322 ?_ fun _ _ => v812981 h 1661 ?_ fun _ _ => ?_
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w784412
    | apply w248741 h | apply h.v707039

end w439130.w276051.w991617
