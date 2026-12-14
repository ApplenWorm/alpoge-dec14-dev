import P.M60881
import P.M03612
import P.M44041
import P.M24603
import P.M37318
import P.M50905
import P.M26103
import P.M92211
import P.M97972
import P.M84032
import P.M22468
import P.M18201
import P.M89291
import P.M38543
import P.M81042
import P.M69030
import P.M82150
import P.M65011
import P.M44830
import P.M29204
import P.M00748
import P.M12961
import P.M05978
import P.M93780
import P.M39497
import P.M16906
import P.M61550
import P.M38493
import P.M53683
import P.M51074
import P.M82396
import P.M37449
import P.M91361
import P.M40096
import P.M55747
import P.M05328
import P.M29663
import P.M95227
import P.M85621
import P.M23581
import P.M40099
import P.M83423
import P.M70243
import P.M62078
import P.M39057
import P.M13368
import P.M34612
import P.M75934

namespace w439130.w276051.w306826
open w439130.w611278 w439130.w611278.w960669 w439130.V.w618655 w439130.w276051.w991617 w439130.w276051.w524217 w595962
open scoped Nat

theorem w790504 : w960669.w836271 where
  w727006 := w174552
  diagonal := w791345
  invertible := w849057
  volume := w205788
  form := w303980
  w939576 := w577388
  point := w792108
  chain := w761032
  minor := w415156
  w324956 := w038632
  w864399 := w196887
  w382262 := w328712
  projection := w778613
  levelZero := w403720
  sections := w743178
  kernel := w824233
  w290733 := w688510
  w630204 := w631544
  step := w870789
  all := w121410
  evaluation := w109524
  w122260 := w122260
  w691511 := w383004
  shape := w190282
  change := w496321
  flat := w296806
  rank := w434201
  w703057 := w594735
  roots := w067325
  positivity := w709253
  w199792 := w662625
  sized := w117320
  w908309 := w908309
  w122511 := w766939
  w046266 := w698663
  complex := w557204
  points := w641737
  top := w664929

def w823079 : ℕ → ℕ → ℕ := w037900 w542445 w519807

theorem v056301 : v429426 w823079 :=
  w152499 w638143 w694227 w455292 (w775261 w923208 w556792)
    (w489328 w556792) _ _ (w059049 w923208) w217659

theorem w996777 (g n : ℕ) : w823079 g n ≤ ack 6 (g + n + 5) := by
  have h := w660315 (le_refl 4)
  rw [Nat.add_comm _ 5]
  refine (w962531 (c := 100) le_rfl ?_ (by omega)).trans (w120644 5 5 _)
  generalize (ack 4)^[5] = H at h
  have h₁ := w826526 h g n
  have h₂ := (w121565 h g).trans (h.w324033 le_rfl (Nat.le_add_right g n))
  have hg : g ≤ H^[0] (g + n) := Nat.le_add_right g n
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold w823079 w037900
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact w574652 h (by decide) (by omega) | apply w324654 h | apply h.v707039
    | apply h.v904578 | apply h.v049081 | apply h.v435866

theorem w937206 : w071044 (w247265 w823079) fun g n M d => ack 23 (g + n + M + d + 5) :=
  w226575 w790504 v056301

theorem w253638 : w071044 (fun g n => (ack 9 (g + n + 5))!) fun g n M d => ack 23 (g + n + M + d + 5) :=
  fun g n => ⟨Nat.factorial_pos _, fun M hM hd => (w937206 g n).2 M hM
    ((Nat.dvd_factorial (w937206 g n).1 (w012654 w996777 g n)).trans hd)⟩

end w439130.w276051.w306826
