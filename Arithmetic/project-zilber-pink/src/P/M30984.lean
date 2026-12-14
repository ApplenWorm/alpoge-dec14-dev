module

public import P.M28054
import P.M68072

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

namespace w248723
def w942977 (D : ℕ) (𝔴 : List (w617383 p m × w702044 p)) : w033884 (Ω.Sub Unit) :=
  (𝔴.map fun l => X.w868153 0 l.1 D l.2).prod
def w857491 (D : ℕ) (𝔴 : List (w617383 p m × w702044 p)) : Ω.F := X.w942977 D 𝔴 • X.ζ (v657442 (v663444 0))
abbrev _root_.w357961.w560388.w351584 (p m : ℕ) [Fact p.Prime] (ι : Type) :=
  List (w617383 p m × (ι → w702044 p))
def _root_.w357961.w560388.w351584.at (𝔴 : w351584 p m ι) (i : ι) : List (w617383 p m × w702044 p) :=
  𝔴.map fun l => (l.1, l.2 i)
def w341874 (𝔴 : w351584 p m ι) (D : ℕ) (i : ι) : w033884 (Ω.Sub Unit) := X.w942977 D (𝔴.at i)
def v662648 (𝔴 : w351584 p m ι) (D : ℕ) (i : ι) : Ω.F := X.w857491 D (𝔴.at i)
theorem w765991 (𝔴 w974467 : w351584 p m ι) (D : ℕ) (i : ι) :
    X.w341874 (𝔴 ++ w974467) D i = X.w341874 𝔴 D i * X.w341874 w974467 D i := by
  simp [w341874, w942977, w351584.at]
theorem w580030 (𝔴 w974467 : w351584 p m ι) (D : ℕ) (i : ι) :
    X.v662648 (𝔴 ++ w974467) D i = X.w341874 𝔴 D i • X.v662648 w974467 D i := by
  simp [v662648, w857491, w341874, w942977, w351584.at, mul_smul]
theorem w636421 (D : ℕ) (i : ι) : X.v662648 ([] : w351584 p m ι) D i = X.ζ (v657442 (v663444 0)) := by
  simp [v662648, w857491, w942977, w351584.at]

def _root_.w357961.w560388.w571409 (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → w702044 p))) : w351584 p m ι :=
  𝔞.map fun l => (v663444 l.1, l.2)
section
variable {𝔞 w367181 : List (ℕ × (ι → w702044 p))} (nd : (𝔞.map Prod.fst).Nodup)
  (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem w267370 : w249114 p (X.v662648 (w571409 p m 𝔞)) fun D i =>
    w287216 (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.w110838 l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (v657442 (v663444 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else v663444 l.1).sum)) := by
  change w249114 p _ (w662677.rhs X 𝔞)
  induction 𝔞 with
  | nil =>
    refine w249114.v712382 fun D i => ?_
    simp [v662648, w857491, w942977, w571409, w351584.at, w662677.rhs, w662677.w560527, w662677.v821038]
  | cons l 𝔞 ih =>
    obtain ⟨n1, w570428⟩ := List.nodup_cons.1 nd
    refine (w249114.v712382 fun D i => ?_).trans
      (((ih w570428 fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul _).trans
        (w662677.w072827 X h0 fun l' hl' e => n1 (e ▸ List.mem_map_of_mem hl')))
    simp [v662648, w857491, w942977, w571409, w351584.at, mul_smul]
theorem w078177 (h : 𝔞.Perm w367181) : w249114 p (X.v662648 (w571409 p m 𝔞)) (X.v662648 (w571409 p m w367181)) :=
  (X.w267370 nd h0).trans (.trans (.v712382 fun D i => w662677.w198927 X h D i)
    (X.w267370 ((h.map Prod.fst).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem w853969 : w509634 (X.w110838 0) p (X.v662648 (w571409 p m 𝔞)) :=
  (w662677.w471705 X h0).w051283 (X.w267370 nd h0).symm
end
end w248723

end w357961.w560388
