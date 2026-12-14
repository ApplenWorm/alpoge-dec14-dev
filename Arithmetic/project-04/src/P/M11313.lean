module

public import P.M64110
public import P.M24813

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961.w708050
universe u
open w322504
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → w322504.{u} R} {N N' : w322504.{u} R}
  (U : v821677 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w269415 (U' : v821677 𝒰 M' N') {φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052}
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.v500975 S ≤ U.v500975 T) :
    U'.v500975 (fun i => (φ i).app ι (S i)) ≤ U'.v500975 fun i => (φ i).app ι (T i) :=
  (U'.w521594 ι).w595163.2 <| ((U.w521594 ι).w595163.1 l).congr' <|
    h.mono fun i hi => (hi.w622102 (S i) (T i)).symm

theorem w715616 (U' : v821677 𝒰 M' N') {φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052}
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.v500975 S = U.v500975 T) :
    U'.v500975 (fun i => (φ i).app ι (S i)) = U'.v500975 fun i => (φ i).app ι (T i) :=
  le_antisymm (w269415 U U' h e.le) (w269415 U U' h e.ge)

end w357961.w708050
