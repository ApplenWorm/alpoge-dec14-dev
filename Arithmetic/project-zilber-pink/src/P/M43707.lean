module
public import P.M35139
public import P.M38463
public import P.M00053
public import P.M47682

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

theorem w217933 (w795580 : ∀ A : v746865, Nonempty (v622112 A)) : w370318 := by
  intro L _ _ _ A ω
  let b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L :=
    Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) L ω
  have hb : ∀ j, b j = (ω j : L) := fun j =>
    Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) L ω j
  obtain ⟨w613781⟩ := w493996.v221347 L b A
  obtain ⟨deg⟩ := w795580 A
  refine ⟨b, hb, w613781, fun S hS => w613781.w918207 S hS, fun U hU => w613781.w997313 U hU,
    fun S ε hε => w613781.v279909 S ε hε, fun ℓ _ _ _ S a ha => w613781.w809857 ω hb deg ℓ S a ha,
    fun P _ ι => w613781.w248425 ω hb P ι⟩

end w883580.Field
