import P.M26994

namespace w439130.w902588

structure v741353 : Prop where
  w482450 : w325526
  w246212 : w325526 → w900823
  w139762 : w325526 → w900823 → w740959
  loc : w186652 → w454377
  w382262 : w186652 → w454377 → w527779 ∧ (w290191 → w277282)
  w129552 : w186652 → w454377 → w527779 → w792033 ∧ w566830 ∧ (v381901 → w290191 → w014104)
  nodal : w186652 → w454377 → w527779 → w792033 → v381901 ∧ w290191
  trace : w325526 → w900823 → w792033 → w738162 → w527604 → w277282 → w290191 → w014104 →
    v436139 ∧ w961780 ∧ w723051 ∧ w975497
  height : w325526 → w900823 → w792033 → w738162 → w277282 → w014104 → w975497 → v204334
  w290733 : w325526 → w900823 → w792033 → w566830 → w738162 → w277282 → v436139 → w975497 → v204334 → v494048
  age : w325526 → w900823 → w792033 → v381901 → w014104 → w738162 → w277282 → v436139 → w723051 →
    w961780 → w975497 → v204334 → v494048 → v028199
  pair : w325526 → w900823 → w277282 → v436139 → v204334 → v028199 → Core
  field : w325526 → v436139 → (Core → v475981) ∧ w080846 ∧ w453361

structure w283650 : Prop where
  bound : v475981
  w325851 : w080846
  w335938 : w453361
  w050415 : w014104
  connected : v381901
  w614348 : w277282
  pairing : v436139
  w439052 : w975497
  positivity : v204334
  slope : v494048
  w382262 : w738162
  w268282 : w527604
  model : w792033
  nodal : w290191

theorem v741353.v357201 (h : v741353) : w283650 :=
  have c := h.w482450
  have a := h.w246212 c
  have G : w186652 := ⟨c, a, h.w139762 c a⟩
  have K := h.loc G
  have W := (h.w382262 G K).1
  have S := h.w129552 G K W
  have n := h.nodal G K W S.1
  have b := (h.w382262 G K).2 n.2
  have s := S.2.2 n.1 n.2
  have t := h.trace c a S.1 W.w382262 W.w268282 b n.2 s
  have p := h.height c a S.1 W.w382262 b s t.2.2.2
  have l := h.w290733 c a S.1 S.2.1 W.w382262 b t.1 t.2.2.2 p
  have f := h.field c t.1
  ⟨f.1 (h.pair c a b t.1 p (h.age c a S.1 n.1 s W.w382262 b t.1 t.2.2.1 t.2.1 t.2.2.2 p l)), f.2.1, f.2.2, s, n.1, b,
    t.1, t.2.2.2, p, l, W.w382262, W.w268282, S.1, n.2⟩

end w439130.w902588
