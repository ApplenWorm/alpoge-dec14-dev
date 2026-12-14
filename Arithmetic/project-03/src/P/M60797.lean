module
public import P.M01166

@[expose] public section

noncomputable section

open Polynomial

namespace w439130.w250134

abbrev w483981 (ι : Type) : Type := ι × ι × ι × ι

abbrev v189202 (ι : Type) : Type := {v : Finset ι × ι × ι // v.2.1 ≠ v.2.2 ∧ v.2.1 ∈ v.1 ∧ v.2.2 ∈ v.1}

variable {ι : Type} [DecidableEq ι]

abbrev w324842 (Q : Set (w483981 ι)) (v : v189202 ι) : Prop := v370472.w289150 Q v.1.1 v.1.2.1 v.1.2.2

abbrev w473284 [Fintype ι] {R : Type} [CommRing R] (r : w483981 ι → R) (v : v189202 ι) : R[X] :=
  v370472.w617463 r v.1.1 v.1.2.1 v.1.2.2

theorem w654586 [Fintype ι] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : w483981 ι → R) (v : v189202 ι) : w473284 (fun q => f (r q)) v = (w473284 r v).map f := by
  simp only [w473284, v370472.w617463, v370472.w379305, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem w031211 {Q : Set (w483981 ι)} {A : Finset ι} {i : ι} (h : v370472.w733139 Q A i) (hA : 2 ≤ A.card) :
    ∃ v, w324842 Q v := by
  cases h with
  | leaf => simp at hA
  | node _ _ _ hc _ _ _ => exact ⟨⟨(_, _, _), hc.1, hc.2.1, hc.2.2.1⟩, hc⟩

structure w177396 : Prop where
  w589153 : v370472.w939154
  w153880 : v370472.w800281
  w394362 : v370472.w668125
  w862706 : v370472.w631594
  w213091 : v370472.w364431
  w343058 : v370472.w986423
  w922607 : v370472.w240471

end w439130.w250134
