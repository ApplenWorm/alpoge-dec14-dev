module
public import P.M17540

@[expose] public section

namespace w439130.V.w052580

open w351061

theorem w955011 (w833823 : w610495) (w351038 : w930427)
    (w188932 : w394570) (w960514 : w892421) (hLog : w520654)
    (w194282 : w193880) (w228464 : w608730) : w342689 := by
  intro k _ _ V n hn Y hY F _ _ _
  obtain ⟨A, hA, hE⟩ := w194282 w833823 w351038 w188932 w960514 hLog k V.v777681 n Y hn hY F
  exact w228464 k V F A hA hE

theorem w572269 (w912555 : w530084) (w751277 : w385554)
    (hDiv : w991952) (w552858 : w330179) (w140347 : w690212)
    (w064394 : w111813) : w613402 :=
  w064394 (w751277 w912555) hDiv w552858 w140347

theorem w048498 {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ} {S T : Set K}
    (hST : S ⊆ T) {ω : w187923 k K n m} (hω : w818004 k n m S ω) :
    w818004 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => hST (hc a), fun a e i => hST (hz a e i), rfl⟩

theorem w229612 (w208019 : w282382) (hMod : w508468)
    (w436837 : w801141) (w064394 : w613402) (w408410 : w342689) :
    w610358 := by
  intro k _ _ V n hn w232560 F _ _ _
  obtain ⟨hT, m, ω, w418712, hω⟩ := w232560
  obtain ⟨J, A, hA, hcov⟩ := w208019 k V.v777681 n hT (hMod k V)
  obtain ⟨Y, hY⟩ := w436837 k V.v777681 (hMod k V) J A (fun j => (hA j).1) hcov
  refine w408410 k V n hn Y ⟨hT, m, ω, w418712, fun i b q => ?_⟩ F
  obtain ⟨j, p, hp⟩ := hY b q
  exact w048498 hp (w064394 k _ n m (A j) (hA j) hT (ω i) (hω i) p)

theorem w555274 (hMod : w508468) (w497603 : w960877)
    (w408410 : w342689) : w024004 := by
  intro k _ _ V n hn w232560 F _ _ _
  obtain ⟨hT, m, ω, w418712, hω⟩ := w232560
  obtain ⟨Y, hY⟩ := w497603 k V.v777681 n m (n + 1) ω (hMod k V) hω
  exact w408410 k V n hn Y ⟨hT, m, ω, w418712, hY⟩ F

theorem w806683 (w833823 : w610495) (w208019 : w282382)
    (w351038 : w930427) (w188932 : w394570) (w960514 : w892421)
    (hLog : w520654) (w194282 : w193880) (w228464 : w608730)
    (hMod : w508468) (w436837 : w801141) (w912555 : w530084)
    (w751277 : w385554) (hDiv : w991952) (w552858 : w330179)
    (w140347 : w690212) (w064394 : w111813) : w610358 :=
  w229612 w208019 hMod w436837
    (w572269 w912555 w751277 hDiv w552858 w140347 w064394)
    (w955011 w833823 w351038 w188932 w960514 hLog w194282 w228464)

end w439130.V.w052580
