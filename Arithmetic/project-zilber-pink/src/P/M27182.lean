module
public import P.M25131

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w888500
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w893040 {k : ℕ} (E : h.w555175 k) {p : L × L} (hp : E.w932892 p) : h.w152852 (E.v892529 p) := by
  refine ⟨?_, fun a => ?_⟩
  · refine Set.Finite.subset (((Set.finite_Iic (2 * E.w492462)).image
      (fun e => (E.w915440 e).map (w904492.w781849 p e))).union (Set.finite_singleton ⊤)) ?_
    rintro _ ⟨a, rfl⟩
    rw [w904492.v999155.w542641 E.tov999155 hp]
    by_cases he : E.v498322 a ≤ 2 * E.w492462
    · exact Or.inl ⟨E.v498322 a, he, rfl⟩
    · exact Or.inr (w904492.v999155.w254140 E.tov999155 hp (by omega))
  · rw [w904492.v999155.w542641 E.tov999155 hp]
    exact v747052.v968609.map _ (w904492.v999155.w686196 E.tov999155 (fun v b => (E.fin v).2 b) 0 (E.v498322 a)).2

end w888500
end w883580.Field
