import P.M25107
import P.M12351
import P.M00488
import P.M73446
import P.M58321
import P.M29495
import P.M41704
import P.M25818
import P.M99834

namespace w439130.w276051.w306826
open w439130.w611278 w439130.w611278.w681870

theorem w562150 : w594461 := (w313551 w790504 w350170 v056301 w996777).1

theorem w923460 : w239330 fun g n d => ack 28 (g + n + d + 5) :=
  (w313551 w790504 w350170 v056301 w996777).2.1

theorem w879507 : w094780 fun g n d => ack 28 (g + n + d + 5) :=
  (w313551 w790504 w350170 v056301 w996777).2.2

theorem w632030 : w377581 fun g n d => ack 28 (g + n + d + 5) := fun n K _ A hA S hS m hm =>
  w395983 w736774 w694197 w292568 _ _ _ m _
    (fun x hx => w221130 K A x hx.isIntegral) hm (w923460 n K A hA S hS m hm)

theorem w647942 : w710469 := fun g => by
  obtain ⟨K, _, A, S, hg, hA, hS⟩ := w533098 g
  obtain ⟨m, hm, -⟩ := w909021 K A hA S hS
  exact ⟨K, ‹_›, A, S, m, hg, hA, hS, hm, fun L _ _ a => w223029 K L a A⟩

end w439130.w276051.w306826
