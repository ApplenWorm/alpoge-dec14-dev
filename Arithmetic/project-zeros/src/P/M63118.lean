module

public import P.M67794
public import P.M25329
public import P.M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w087973

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w583414 (w : w883580.Field.v690086.w178017 L) {r : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q₁ m : ℕ}
    [NeZero q₁] [NeZero m] (X : Fin (r + 1) × ν → w131897 → w778835 w.D q₁) (T : w131897 → Fin (r + 1) × ν → w778835 w.D m)
    (hU : w369767 (v908891 (fun o x => X x o) T)) {S : ℝ} (hH : H (v908891 (fun o x => X x o) T) ≤ S ^ 2) (B : w036615)
    (j : Fin (r + 1)) (hB : B.Is (v908891 T fun o (x : {x : Fin (r + 1) × ν // x.1 < j}) => X x o)) :
    w225675 (B.top w.W) ^ 2 ≤ S ^ 2 := by
  rw [hB.top, w761826 hB.v807956]
  refine (w883580.w340130 hB.v807956).trans ?_
  have hsurj : Function.Surjective (fun p : (Fin (r + 1) × ν → w778835 w.D q₁) ×
      (Fin (r + 1) × ν → w778835 w.D m) =>
      (p.2, fun x : {x : Fin (r + 1) × ν // x.1 < j} => p.1 x.1)) := by
    rintro ⟨t, g⟩
    refine ⟨(fun x => if hx : x.1 < j then g ⟨x, hx⟩ else 0, t), Prod.ext rfl (funext fun x => ?_)⟩
    exact dif_pos x.2
  have hc := Fintype.card_le_of_surjective _ hsurj
  calc Real.log (Fintype.card ((Fin (r + 1) × ν → w778835 w.D m) ×
        ({x : Fin (r + 1) × ν // x.1 < j} → w778835 w.D q₁)))
      ≤ Real.log (Fintype.card ((Fin (r + 1) × ν → w778835 w.D q₁) ×
        (Fin (r + 1) × ν → w778835 w.D m))) :=
        Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
    _ = H (v908891 (fun o x => X x o) T) := (w369767.H hU).symm
    _ ≤ S ^ 2 := hH

end w920300.v493898.w087973
