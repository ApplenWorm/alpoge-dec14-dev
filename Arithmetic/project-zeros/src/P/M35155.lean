module
public import P.M34069
public import P.M04769
public import P.M00916
public import P.M23067
public import P.M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

variable {w : w883580.w178017}

theorem w827267 {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ em : ℝ}
    (I : w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ em) {D' R' o' ν' U' δ' w584004 Λ' em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ w584004)
    (hΛ : Λ ≤ Λ') (he : em ≤ em') :
    ∃ I' : w737879 w sc h η β r Φ q q₁ w914655 k₀ D' R' o' ν' lo U' δ' w584004 S Λ' em', I'.y = I.y := by
  refine
    ⟨{ w575426 := I.w575426
       w153901 := I.w153901
       w695988 := I.w695988
       w596659 := I.w596659
       y := I.y
       rat := v477383.w975957 I.rat hR hD ho
       w847700 := I.w847700.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => v477383.w879698 (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := v477383.w132258 I.mod hΛ he
       w639505 := I.w639505 }, rfl⟩
  intro Q _ hQ w463900 J
  exact v477383.w879698 (I.abv Q hQ (fun α => ⟨(w463900 α).1, (w463900 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end w920300.v599355.w148757
