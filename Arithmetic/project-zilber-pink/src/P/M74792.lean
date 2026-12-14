module
public import P.M63944
public import P.M98836

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w973670
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w696642

theorem w051669 {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (X : ∀ γ, w131897 → w778835 D (w340002 γ)) (h : w369767 (fun o γ => X γ o)) : w369767 (fun o α => X (pos α) o) := by
  let f : (∀ γ, w778835 D (w340002 γ)) →+ (∀ α, w778835 D (w340002 (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if hγ : ∃ a, pos a = γ then
      cast (congrArg (fun γ => w778835 D (w340002 γ)) hγ.choose_spec) (y hγ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : κ) (e : pos a = pos α),
        cast (congrArg (fun γ => w778835 D (w340002 γ)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hγ : ∃ a, pos a = pos α then
      cast (congrArg (fun γ => w778835 D (w340002 γ)) hγ.choose_spec) (y hγ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact w369767.comp h (w904530 f hf)

end w883580.Field.v690086.w993584.w973670
