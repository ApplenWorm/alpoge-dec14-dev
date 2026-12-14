module
public import P.M03944
public import P.M39298

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NumberField
namespace w883580.Field
open w357961

theorem Ext.w605269 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : v746865) (deg : v622112 A)
    (w727006 : deg.w339979 2000) (exact : w230002 A) (frob : w347031 A) (input : w370318) :
    ∃ h : Ext L, h.A = A ∧ HEq h.deg deg := by
  classical
  let ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L) :=
    Module.finBasisOfFinrankEq ℤ (𝓞 L) (NumberField.RingOfIntegers.rank L)
  obtain ⟨b, hb, w613781, hwe, hwx, hd, w890153, w418967⟩ := input L A ω
  refine ⟨
    { D := Fin (Module.finrank ℚ L)
      ω := ω
      b := b
      b_eq := hb
      A := A
      deg := deg
      w727006 := w727006
      exact := exact
      frob := frob
      W := w613781.W
      dense := fun κ _ S ε hε => hd S ε hε
      e := w613781.e
      e_inj := w613781.e_inj
      w878645 := w613781.w878645
      e_map := w613781.e_map
      w578560 := w613781.w578560
      w100757 := w613781.w100757
      w921794 := w613781.w921794
      ext := w613781.ext
      w196184 := w613781.w196184
      w645920 := w613781.w645920
      w918207 := fun S hS => hwe S hS
      w997313 := fun U hU => hwx U hU
      w670872 := fun σ κ _ S => by
        letI := Classical.decEq κ
        exact (w613781.w407196 σ S).choose
      w136030 := by
        intro σ κ _ inst S
        obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
        exact (w613781.w407196 σ S).choose_spec
      scalar := by
        intro ℓ κ _ _ S a ha
        exact w890153 ℓ S a ha
      w009409 := by
        intro P hP ι g κ _ _ S
        exact (w418967 P hP ι).1 g S
      w099784 := by
        intro P hP ι κ κ' _ _ _ _ S S'
        exact (w418967 P hP ι).2.1 S S'
      w738573 := by
        intro P hP ι κ κ' _ _ _ _ t S
        exact (w418967 P hP ι).2.2.1 t S
      w027194 := by
        intro P hP ι U
        exact (w418967 P hP ι).2.2.2 U }, rfl, HEq.rfl⟩

end w883580.Field
