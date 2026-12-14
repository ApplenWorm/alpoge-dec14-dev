module
public import P.M03944

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NumberField
namespace w883580.Field.w723666

theorem w838342 {L : Type} [Field L] [NumberField L] (a : 𝓞 L) :
    ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) := by
  obtain ⟨y, hy⟩ := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 L) a
  rw [Algebra.intNorm_eq_norm] at hy
  refine ⟨y, ?_⟩
  rw [← hy, eq_intCast]

end w883580.Field.w723666
