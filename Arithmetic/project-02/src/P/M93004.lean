module
public import P.M34407
public import P.M82343
public import P.M34581

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open MvPolynomial Module w351061 w439130.V w439130.V.w618655

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

open Classical in
def v958394 (W : ι → C) (i : ι) : C := if W i = 0 then 1 else W i

theorem w880010 (W : ι → C) (i : ι) : v958394 W i ≠ 0 := by
  unfold v958394
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem w592923 (W : ι → C) (i : ι) : v958394 W i ∈ gen W := by
  unfold v958394
  split_ifs
  · exact one_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

def w335607 (W : ι → C) : Fin (Fintype.card ι + 1) → C :=
  Fin.cons 1 fun b => v958394 W ((Fintype.equivFin ι).symm b)

theorem w574127 (W : ι → C) (b : Fin (Fintype.card ι + 1)) : w335607 W b ∈ gen W := by
  induction b using Fin.cases with
  | zero => simp [w335607]
  | succ b => simpa [w335607] using w592923 W _

theorem w938025 (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (w335607 W)) = gen W := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨b, rfl⟩
    exact w574127 W b
  · rintro _ ⟨i, rfl⟩
    by_cases hi : W i = 0
    · rw [hi]; exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ ⟨(Fintype.equivFin ι i).succ, ?_⟩
      simp [w335607, v958394, hi]

def v812463 (W : ι → C) (b : Fin (Fintype.card ι + 1)) : gen W := ⟨w335607 W b, w574127 W b⟩

theorem w121875 (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (v812463 W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (v812463 W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact (w938025 W).symm ▸ z.2
  obtain ⟨z', hz', w808970⟩ := hz
  exact (Subtype.ext w808970 : z' = z) ▸ hz'

def w258928 (W : ι → C) {n : ℕ} (w107538 : Basis (Fin n) (gen W) (Derivation ℚ (gen W) (gen W))) : Pair where
  K := gen W
  M := Fintype.card ι
  x := v812463 W
  x_zero := Subtype.ext (by simp [v812463, w335607])
  x_ne b h := by
    have h' : w335607 W b = 0 := congrArg Subtype.val h
    induction b using Fin.cases with
    | zero => simp [w335607] at h'
    | succ b => exact w880010 W _ (by simpa [w335607] using h')
  w501751 := w121875 W
  n := n
  w107538 := w107538
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def w037091 (T₀ : Finset ι) (s : Fin T₀.card) : Fin (Fintype.card ι + 1) :=
  (Fintype.equivFin ι (T₀.equivFin.symm s : ι)).succ

end w387988.w430892.w870462
