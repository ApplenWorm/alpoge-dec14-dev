module

public import P.M32461
public import P.M98024
import P.M35400

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

theorem v746865.w379865 (A : v746865) {k} (E E' E'' : w904492.v999155 A.M k) (I I' : Finset v642603)
    (hI : Disjoint I I')
    (h : ∀ v a, v747052.v968609 (w127576 w142571.v818032 A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, v747052.v968609 (w127576 w142571.v818032 A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v)
    (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).v892529 p = (E.h A.mass).v892529 p ⊞₂ (E'.h A.mass).v892529 p := by
  exact w904492.add (fun S T hS hT => A.prod.v255836 hI S hS T hT) E E' E'' h h' hg hz p hp
end w357961
