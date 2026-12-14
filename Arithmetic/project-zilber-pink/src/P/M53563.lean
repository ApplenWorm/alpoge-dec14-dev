module
public import P.M21334
public import P.M34780

@[expose] public section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w246978

theorem w374441 {A : Type} [CommRing A] (θ : A) : w694062 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w694062]

end w246978

theorem w458022 (hF : w501476) : w246978 := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (w295993.w478944 K m) :=
    Infinite.of_injective _ (algebraMap K (w295993.w478944 K m)).injective
  refine w295993.w178593 ?_ ha
  have w713276 : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : v973332 (w158898 3 (m + 1))) ≠ v514491 m :=
    fun l hl h => hl (congrArg (fun w : v973332 (w158898 3 (m + 1)) => w.1.1) h)
  rw [w968919, hF p K m _ (w295993.w338200 K m) (θ v) e]
  refine w295993.w410239 hP v (w246978.w374441 (θ v)) he ?_ ?_ ?_ I
  · rw [w295993.w349697]; exact w295993.w048987
  · rw [w295993.w349697]; exact w295993.w495383 (w713276 2 (by decide))
  · rw [w295993.w349697]; exact w295993.w495383 (w713276 0 (by decide))

end w439130.w000119.v692232
