module
public import P.M25131

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189
open w357961 w903466 v767560

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w687414 {k : ℕ} (E : h.w555175 k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) :
    h.w152852 (E.v565840.v892529 ((p.1 : L), (p.2 : L))) := by
  classical
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨?_, fun a => ?_⟩
  · refine (E.tov999155.w677824.image (fun b => b.v892529 ((p.1 : L), (p.2 : L)))).subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, (E.tov999155.w567093 _ a).symm⟩
  · rw [E.tov999155.w567093 _ a, E.tov999155.w515711 _ hq]
    exact v747052.v968609.map _ (E.tov999155.w686196 (fun v b => (E.fin v).2 b) _ _).1

end w883580.Field.w696189
