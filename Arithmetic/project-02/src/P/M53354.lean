import P.M67546
import P.M31356
import P.M73059
import P.M84583
import P.M45507
import P.M59554
import P.M36914
import P.M46158
import P.M56380
import P.M67247
import P.M89100
import P.M76410
import P.M01763
import P.M81378
import P.M48985
import P.M07488
import P.M75240
import P.M69719
import P.M84705
import P.M60222
import P.M85291
import P.M08572
import P.M67930
import P.M99030
import P.M57449
import P.M80495
import P.M83514
import P.M13904
import P.M30221
import P.M32636
import P.M00545
import P.M27410
import P.M15087
import P.M75051
import P.M73012
import P.M25752
import P.M90341
import P.M76152
import P.M80469
import P.M79301
import P.M44397
import P.M19392
import P.M41126
import P.M20242
import P.M83383
import P.M56297
import P.M86129

open w439130.V.w052580

namespace w439130.w633140

theorem w652370 : w836271 where
  trdeg := w954213
  centre := w780309
  discrete := w245807
  w110700 := w675977
  w044104 := w952549
  finiteSupport := w852196
  restriction := w162637
  refine := w572503
  dependent := w158726
  w410111 := w180750
  w508267 := w440110
  w221963 := w567495
  w817967 := w184532
  expand := w930631
  chain := w126372
  w546738 := w280810
  w385246 := w580636
  order := w240373
  w281641 := w263030
  w631139 := w161707
  w345302 := w962980
  w973454 := w172676
  w929751 := w857124
  w036329 := w924958
  baseField := w301061
  w440313 := w102563
  w361512 := w944956
  w341147 := w553141
  w904099 := w080133
  w836192 := w755310
  w365408 := w767008
  w553900 := w512156
  simple := w135389
  w515972 := w794741
  definition := w103240
  w132747 := w503712
  constants := w469082
  w144373 := w087531
  w308922 := w891567
  w031708 := w847085
  transfer := w860034
  w599523 := w495405
  w326043 := w015276
  w209948 := w669644

theorem w512694 : w436947 := (w333453 w505422 w652370).1

theorem w527675 : w494061 := (w333453 w505422 w652370).2.1

theorem w003102 : w951534 := (w333453 w505422 w652370).2.2.1

theorem w972166 : w621581 := (w333453 w505422 w652370).2.2.2.1

theorem w326043 : w730886 := (w333453 w505422 w652370).2.2.2.2.1

theorem w341147 : w828675 := (w333453 w505422 w652370).2.2.2.2.2.1

theorem w904099 : w952401 := (w333453 w505422 w652370).2.2.2.2.2.2.1

theorem w209948 : w862248 := (w333453 w505422 w652370).2.2.2.2.2.2.2.1

theorem w836192 : w955095 := (w333453 w505422 w652370).2.2.2.2.2.2.2.2.1

theorem w361512 : w953299 := (w333453 w505422 w652370).2.2.2.2.2.2.2.2.2

theorem w453908 : w601879 :=
  have chain := w126372 w505422.differentials
  have w817967 := w184532 w505422.differentials w505422.generate
  w710226 w505422.differentials chain
    (w161707 w245807
      (w952549 w505422.w715147 w505422.w073519 w505422.w410771) w817967 w930631
      (w580636 w505422.differentials chain) (w240373 w158726) (w263030 w245807))
    w361512
    (w495405 (w503712 w954213 (w135389 w505422.parameters w512156)
      (w794741 w817967 w767008 w512156) w103240) w469082 w087531)
    w891567

theorem w569055 (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (h : Nonempty (v827334 L K)) :
    w287317 L K ↔ w733592.w287582 L K := (w904099 L K h).1

theorem w689101 (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t u x y : K)
    (h : w843849.w356741 L t u x y) : w579691 (IntermediateField.adjoin L {t}) := by
  refine w836192 L K t (h.2.1.transcendental 0) fun O hO => w843849.w513048 K O t u 1 x y 1 ?_
    (Or.inr one_ne_zero) (Or.inr (Or.inr one_ne_zero)) h.2.2
  have h₁ := (O.valuation_le_one_iff _).2 (hO 6)
  have h₂ := (O.valuation_le_one_iff _).2 (hO 6⁻¹)
  have h₃ : O.valuation (algebraMap L K 6) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (by norm_num))
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h₃)] at h₂
  simpa only [map_ofNat] using le_antisymm h₁ h₂

end w439130.w633140
