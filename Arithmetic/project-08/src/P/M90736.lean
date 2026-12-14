module

public import P.M64110
public import P.M38654

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R] {I : Type} {M : I → v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def w048506 (S : ∀ i, (M i).Sub ι) : Submodule R (ι → ∀ i, (M i).W) :=
  ⨅ i, (S i).1.comap (LinearMap.compLeft (LinearMap.proj i) ι)
omit [Fintype ι] in
theorem w942781 {S : ∀ i, (M i).Sub ι} {x} : x ∈ w048506 S ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf _
def w152699 (S : ∀ i, (M i).Sub ι) : (v747052.v361912 M).Sub ι := ⟨w048506 S, S, fun _ => w942781⟩
omit [Fintype ι] in
theorem w184816 {S : ∀ i, (M i).Sub ι} {x} : x ∈ (w152699 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := w942781
end v747052

namespace w322504.v821677
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → w322504.{u} R} {N : w322504.{u} R}
  (U : v821677 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

def w034931 (ι : Type) [Fintype ι] : BoundedLatticeHom (∀ i, (M i).Sub ι) (N.Sub ι) where
  toFun := U.v500975
  map_sup' := U.w620613
  map_inf' := U.w341674
  map_top' := U.w263658
  map_bot' := U.w971601
theorem w428129 {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.v500975 (fun i => ⨅ j, S j i) = ⨅ j, U.v500975 (S j) := by
  have e : (fun i => ⨅ j, S j i) = Finset.univ.inf S := by
    rw [Finset.inf_univ_eq_iInf]
    exact funext fun i => (iInf_apply).symm
  rw [e, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (U.w034931 ι) _ S
theorem w475450 {J : Type} [Fintype J] (S : J → ∀ i, (M i).Sub ι) :
    U.v500975 (fun i => ⨆ j, S j i) = ⨆ j, U.v500975 (S j) := by
  have e : (fun i => ⨆ j, S j i) = Finset.univ.sup S := by
    rw [Finset.sup_univ_eq_iSup]
    exact funext fun i => (iSup_apply).symm
  rw [e, ← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (U.w034931 ι) _ S
def w079450 {C : ℝ} (hC : ∀ i, (M i).v296260 ≤ C) : w694147.v821677 𝒰 (fun i => (M i).Sub Unit) (N.Sub Unit) where
  cls := (U.w034931 Unit).toLatticeHom
  surj := U.w576980
  w165905 := U.w303562
  bdd := ⟨C, .of_forall hC⟩
end w322504.v821677

end w357961
