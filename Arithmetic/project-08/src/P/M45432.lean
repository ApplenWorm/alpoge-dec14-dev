import P.M57609

namespace w439130.w873140
open w357961 w357961.w322504

theorem w923424 : w093435 := by
  intro p _ B _ _ j Ω N κ η r X P G τ L S S' hS
  have hrel : ∀ A A' : N.Sub Unit, w919496.rel A A' = w553964 A - w553964 (A ⊓ A') := fun _ _ => rfl
  have w681114 : ∀ A A' : Ω.Sub Unit, w919496.rel A A' = w553964 A - w553964 (A ⊓ A') := fun _ _ => rfl
  have e1 := L.length S
  rw [inf_eq_left.2 hS] at e1
  refine ⟨fun h0 w918091 hS' => ?_, fun hle => ?_⟩
  · have e2 := L.length S'
    have w694113 := L.length (S ⊔ S')
    have w033666 := L.length (S ⊓ S')
    rw [inf_eq_right.2 h0] at e1
    rw [inf_eq_left.2 hS', inf_eq_right.2 w918091] at e2
    rw [inf_eq_left.2 (sup_le hS hS'), inf_eq_right.2 (h0.trans le_sup_left)] at w694113
    rw [inf_eq_left.2 (inf_le_left.trans hS), inf_eq_right.2 (le_inf h0 w918091)] at w033666
    simp only [Set.mem_Icc] at e1 e2 w694113 w033666
    have hinf : L.lift (S ⊓ S') = L.lift S ⊓ L.lift S' := L.lift_inf S S' w918091
    have hsup : L.lift S ⊔ L.lift S' ≤ L.lift (S ⊔ S') :=
      sup_le (L.mono le_sup_left) (L.mono le_sup_right)
    have m1 := w863387 S S'
    have w066881 := w863387 (L.lift S) (L.lift S')
    rw [← hinf] at w066881
    refine ⟨?_, ?_⟩
    · rw [w681114, hrel, ← hinf, abs_le]
      constructor <;> linarith
    · rw [hrel, inf_eq_right.2 hsup]
      linarith
  · have e2 := L.length S'
    rw [inf_eq_left.2 (hle.trans hS)] at e2
    simp only [Set.mem_Icc] at e1 e2
    have hK : w553964 (S' ⊓ X.v436134 P) ≤ w553964 (S ⊓ X.v436134 P) := w367611.monotone (inf_le_inf_right _ hle)
    linarith

end w439130.w873140
