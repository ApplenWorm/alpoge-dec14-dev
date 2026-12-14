import Mathlib
import R.M25534
import R.M29553
import R.M19899
import R.M91027
import R.M49707
import R.M24439
import R.M56247
import R.M00602
import R.M24137
import R.M32825
import R.M67668
import R.M59391
import R.M73741
import R.M74315
import R.M16020
import R.M85294
import R.M50338
import R.M10522
import R.M21219
import R.M40780
import R.M48496
import R.M52022
import R.M40511
import R.M73022
import R.M10244
import R.M33294
import R.M51575
import R.M97002
import R.M86594
import R.M76172
import R.M41129
import R.M20737
import R.M87560
import R.M41112
import R.M47901
import R.M19847
import R.M99152
import R.M16639
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

private theorem w042177 : ∀ (T : w933046.{u}), T.v225906 →
    (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ B : T.scheme.IdealSheafData, B * w027093.w411115 T j hj ^ T.mult = T.ideal := by
  intro T hV _ j hj
  obtain ⟨J, w513829⟩ := w163476 T hV j hj
  refine ⟨J, ?_⟩
  rw [mul_comm]
  exact w513829

private theorem w660589 : w535376.{u} := by
  delta w535376
  exact fun T hT X' π Z hπ x' hx' A =>
    w450488 T hT Z X' π hπ x' hx' A

private theorem w898567 (hres : w818840.{u})
    (w828552 : w676715 hres w901071) :
    w027093.w294255.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact w084829
  · intro T hV Y q h inst hq m
    exact w027093.w363812 T hV Y q h hq m
  · exact w027093.w863556
  · exact w027093.w919925
  · exact w027093.w978067 w042177 w705145
  · exact w027093.w920211 w042177
      w705145
  · exact w027093.w670635 w828552

private theorem w246675 (hres : w818840.{u})
    (w828552 : w676715 hres w901071) :
    w681561.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hV K inst f E' m
    exact w685972 T hV K f E' m
  · exact w254129
  · exact w007133
  · exact w997930 w828552 w933046.w855075

private theorem w849604 : w027093.w786817.{u} := by
  refine ⟨w556172, w861453, ?_, ?_, ?_, ?_, ?_⟩
  · intro T j hj K inst1 inst2 f E' w618255 hD I₀ E₀ I₀' w384364 hI hE
    obtain ⟨E'', e, hs, w905690, h1, h2, h3, h4, h5, w911673⟩ :=
      w027093.w961940 T j hj K f E' w618255 hD I₀ E₀ I₀' w384364 hI hE
    exact ⟨E'', e, hs, w905690, h1.symm, h2, h3, h4, h5, w911673⟩
  · intro T K inst1 inst2 f E'
    exact w196013 T K f E'
  · intro T j hj K inst1 inst2 f E' w550553 w967991 w618255
    exact w027093.w826347 T j hj K f E' w550553 w967991 w618255
  · intro T hV hO j hj K inst1 inst2 f E' w550553 w618255 w967991 hV' hpre
    exact w027093.w186638 w042177 w705145 T hV
      hO j hj K f E' w550553.symm w618255 w967991 hV' hpre
  · intro T hV hO j hj K inst1 inst2 f E' w550553 w618255 w967991 hV' hpre
    exact w027093.w397664 w042177 w705145 T hV hO
      j hj K f E' w550553.symm w618255 w967991 hV' hpre

private theorem w124484 : w027093.w397748.{u} := by
  refine ⟨?_, ?_⟩
  · intro T hV hO j hj Y h htop
    exact w027093.w414814 w042177
      w705145 T hV hO j hj Y h htop
  · intro T hV j hj Y h htop
    exact w027093.w116050 w042177
      w705145 T hV j hj Y h htop

private theorem w337158 (hres : w818840.{u}) :
    w404000 hres w901071 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV j hj
    exact w027093.w205123 T j hj
      (w027093.w774237 T hV j hj)
  · intro T inst j hj s hpr w062960
    exact w027093.w863062 hres w901071 T j hj s hpr w062960
  · intro T inst j hj hb s hpr w062960
    exact w027093.w384252 hres w901071 T j hj hb s hpr
      w062960
  · intro T hV j hj S
    exact w027093.w937477 T hV j hj S
  · intro T inst j hj s hpr w062960 t ht
    exact w027093.w528682 hres w901071 T j hj s hpr
      w062960 t ht
  · intro T inst j hj hb s hpr w062960 t ht
    exact w027093.w555562 hres w901071 T j hj hb s
      hpr w062960 t ht
  · intro T hV
    exact w027093.w435803 T hV
  · intro T hV w699123 w634891 j hj hpre w800715 inst s hpr w062960 t ht
    exact w027093.w896740 hres w901071 T hV
      w699123 w634891 j hj hpre w800715 s hpr w062960 t ht
  · intro T hV w699123 w634891 j hj w713276 hb w800715 inst s hpr w062960 t ht
    exact w027093.w126498 hres w901071
      w660589 T hV w699123 j hj hb w800715 s hpr w062960
      (fun t _ => w027093.w399672 hres
        w901071 T j hj (w027093.w006557 T j hj)
        (w027093.w969189 T j hj) s hpr t) t ht
  · intro T inst j hj s hpr w062960 t
    exact w027093.w758714 hres w901071 T j hj s hpr w062960 t
  · intro T inst j hj hb s hpr w062960 t
    exact w027093.w148161 hres w901071 T j hj hb s hpr w062960 t
  · intro X Y f inst I
    exact w412444 I.subschemeι f
  · intro T hV j hj
    exact w027093.w232254 T j hj

private theorem w633636 (hres : w818840.{u}) :
    w992598 hres w901071 :=
  (w078434 hres w901071).v810611

theorem w278437 (hres : w818840.{u}) :
    w027093.w842557 hres := by
  have w359813 := w633636 hres
  have w828552 := w359813.tow872074
  refine
    { w695761 := ?_
      baseChange := w898567 hres w828552
      w230207 := ⟨fun X Y f hf => by have := hf; infer_instance⟩
      w059441 := w124484
      w462208 := w246675 hres w828552
      w624526 := w027093.w624526
      w846500 := w849604
      core := w359813
      w064477 := w337158 hres }
  intro L j T hV hj Y q h inst hq E' hV' w713276 hempty B' hB'
  exact w291689.w743323 hres L j T hV hj Y q h hq E' hV'
    w713276 hempty B' hB'

theorem w121032 (hres : w818840.{u}) :
    w676715 hres w901071 :=
  (w278437 hres).tow872074

theorem w737313 (hres : w818840.{u}) :
    ∀ (n : ℕ) (L O : w015599.{u}),
      w715467 (fun d => d < n) L O →
      ∀ (j : ℕ),
        w883508 (fun d => d ≤ n) j ((w605563 hres).w645358 L j) L :=
  w934532 hres (w278437 hres)

theorem w853033 (hres : w818840.{u}) :
    ∀ (n : ℕ) (L O : w015599.{u}),
      w715467 (fun d => d < n) L O →
      w516871 (fun d => d ≤ n) fun j => (w605563 hres).w645358 L j :=
  w613209 hres (w278437 hres)

end w947660
