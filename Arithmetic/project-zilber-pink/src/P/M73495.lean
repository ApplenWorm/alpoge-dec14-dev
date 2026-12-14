module
public import P.M91243
public import P.M59638
public import P.M21605
public import P.M47067
public import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w788852
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w055840 (w : w178017 L) (p : v921748 L) {ν : Type} [Fintype ν] [DecidableEq ν] {w340002 : ν → ℕ}
    [∀ γ, NeZero (w340002 γ)] (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (hX : w369767 fun o γ => X γ o) {κ : Type} [Fintype κ]
    (pos : κ → ν) (hpos : Function.Injective pos) (s : κ → ℝ≥0) :
    w950391 w.tov166225 (w392675 w.W (fun α => w487558 p (X (pos α))) s) := by
  classical
  let r : (∀ γ, w778835 w.D (w340002 γ)) →+ (∀ α : κ, w778835 w.D (w340002 (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : w778835 w.D (w340002 (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : w369767 fun o (α : κ) => X (pos α) o := hX.comp (w904530 r hr)
  have hI : w380137 fun α => X (pos α) := (w834876.mp hU).2
  have hC : w380137 fun α => w487558 p (X (pos α)) :=
    w908958 hI (fun _ x => p.1.ι (w136914 (w.v072991 1) x))
  exact w326889 (h := w.tov166225) _ hC s

end w883580.Field.v690086.w993584.w788852
