import P.M08416
import P.M34108
import P.M36312

namespace w439130.Flat
open w439130.w906888

structure w076058 : Prop where
  ring : w343613
  w061424 : w437652
  conductor : w520344
  w023846 : w673687
  element : w121825
  arch : w013638
  place : w224371
  w611455 : w454718
  w302998 : w085304
  values : w830469
  identity : w739527
  w199037 : w098176
  formula : w723718

theorem w465272 (h : w076058) (hc : w362283) (hb : w890842) (hr : w407550) :
    v861628 :=
  h.formula (h.w302998 (h.element (h.w023846 h.w061424 h.conductor) hb) (h.arch hc) (h.place hb hr))
    (h.values h.ring (h.w611455 hc)) h.identity h.w199037

namespace v033979
structure w836271 : Prop where
  two : w699321
  loc : w093169
  second : w672365
  w755921 : w750346
  w159529 : w265599
  mono : w466060
  step : w046173
  w382262 : w698235
  base : w769395
  choice : w915604
  w392772 : w181458
  finite : w988227
  infinite : w686136
  w903181 : w043450
  cover : w274618
  slope : w072243

theorem w911771 (h : w076058) (s : w836271) (hc : w362283) (hb : w890842) (hr : w407550)
    {E : ℕ} {B : ℕ → ℕ → ℕ} (hE : 2 ≤ E) (hB : ∀ a, 2 ≤ a → w806389 E 2 a (B a)) :
    w780692 (w185777 fun a => w965443 (B (5 * a ^ 2))) E :=
  have loc := s.loc h.w061424
  s.slope h.w199037 (s.base hb)
    (s.cover s.two loc s.choice (s.finite h.ring s.two loc (s.w392772 hc)) (s.infinite h.ring s.two loc hb) s.w903181
      s.w382262 (s.step s.second) s.mono)
    (s.w159529 s.second (s.w755921 s.second)) E _ hE fun a ha =>
      w465272 h hc hb hr E 2 a _ two_pos ha (hB _ (by nlinarith))
end v033979

end w439130.Flat
