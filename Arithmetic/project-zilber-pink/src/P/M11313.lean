module

public import P.M64110
public import P.M24813

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961.w708050
universe u
open w322504
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → w322504.{u} R}
  {N N' : w322504.{u} R}
  (U : v821677 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem w345618 (U' : v821677 𝒰 M' N') {φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052}
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) (S : ∀ i, (M i).Sub ι) :
    w553964 (U'.v500975 fun i => (φ i).app ι (S i)) = w553964 (U.v500975 S) := by
  rw [U'.w303562, U.w303562]
  exact w024202 (h.mono fun i hi => hi ι (S i))

theorem w269415 (U' : v821677 𝒰 M' N') {φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052}
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.v500975 S ≤ U.v500975 T) :
    U'.v500975 (fun i => (φ i).app ι (S i)) ≤ U'.v500975 fun i => (φ i).app ι (T i) := by
  rw [← inf_eq_left]
  refine eq_of_le_of_not_lt inf_le_left fun hlt => (w367611 hlt).ne ?_
  rw [← U'.w341674, w345618 U U' h, ← inf_eq_left.2 l, ← U.w341674, ← w345618 U U' h]
  congr 2
  exact funext fun i => (((φ i).app ι).map_inf' _ _).symm

theorem w715616 (U' : v821677 𝒰 M' N') {φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052}
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.v500975 S = U.v500975 T) :
    U'.v500975 (fun i => (φ i).app ι (S i)) = U'.v500975 fun i => (φ i).app ι (T i) :=
  le_antisymm (w269415 U U' h e.le) (w269415 U U' h e.ge)

end w357961.w708050
