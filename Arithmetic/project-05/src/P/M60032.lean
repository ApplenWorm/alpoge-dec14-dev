module
public import P.M10404
public import P.M90253
public import P.M51827
public import P.M78690
public import P.M36263
public import P.M04237
public import P.M57748
public import P.M63490
public import P.M60355
public import P.M76393
public import P.M86323
public import P.M94541
public import P.M99271
public import P.M70008
public import P.M69953
public import P.M84208
public import P.M28402
public import P.M66727
public import P.M08800
public import P.M40258
public import P.M29224
public import P.M20872
public import P.M99913
public import P.M32822
public import P.M05858
public import P.M25007
public import P.M46560

@[expose] public section

namespace w439130.V.w052580
open w439130.V.w618655 w439130.V.w214750

theorem w337454 {G : ℕ → ℕ} (h₀ : w767388 G) (w727006 : w855058 G v074912.v602443) :
    (w329409.w891731 (w126701^[3] G) → w845069 (w126701 (w126701^[3] G))) ∧
      (w329409.w196772 (w126701^[3] G) → w259461 (w126701 (w126701^[3] G))) := by
  have top := w727006 _ (h₀.w375972 0 3)
  have three : w126701^[0 + 3] G = w126701 (w126701^[2] G) := Function.iterate_succ_apply' w126701 2 G
  have both := w766495 w051603 w033339 (h₀.w812168 2)
  rw [← three] at both
  exact w917334 w052696 (w431038 w001613)
    (w185554 (w074838 w993470 w974879) w745965
      (w221877 (w185843 w693680
        w072966 w514467)))
    _ _ (w310975 (h₀.w812168 3)) top both.1 both.2

theorem w946776 (w : w211980) (e : w313652) (h : w329409.w451509) : w688181 := by
  have a := w337454 w.1 fun _ h => (w.2.2 _ h).w505422.1
  have b := w337454 e.1 fun _ h => (e.2.2 _ h).weak.w505422.1
  unfold w329409.w451509 w329409.w068828 w329409.w647761 at h
  unfold w688181 w889265 w866020 w329409.w068828 w329409.w647761
  exact ⟨⟨w109543 _ h.2.1, b.1 h.2.2.1⟩, w109543 _ h.1.1, a.2 h.1.2.2.1⟩

theorem w737000 (h : w688181) : w316916 :=
  w150433 (w982776 (w538884 w934060
    w387224 w884930 w060455 w001613 w439284
    w093331) w884930 w974879 w745965
    w072966) _ h.1.2

end w439130.V.w052580
