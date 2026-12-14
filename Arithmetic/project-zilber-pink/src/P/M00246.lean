module
public import P.M42020
public import P.M82388
public import P.M19620

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w003011
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w596481 {sc : w816080} {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ w381627, a i = 0)
    (J : ∀ i : w381627, w.w514595 sc i.1.2 (w340002 i.1.1) (a i.1)) (hc : w.w809109 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : w131897 → w778835 w.D (w340002 γ)} (hX : w369767 X) :
    w521195 (w.w897876 w381627 J γ X) := by
  have hC := w.tov166225.toExt.w038301
  have h0 : w521195 (0 : w.W.M.F) := fun p _ => by simp
  have key : ∀ l : List w.W.M.F, (∀ x ∈ l, w521195 x) → w521195 (l.foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons y l ih =>
      intro hl
      simp only [List.foldr_cons]
      exact hC.2.1 _ _ (hl y List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  unfold w178017.w897876 w381257
  refine key _ fun x hx => ?_
  obtain ⟨τ', -, rfl⟩ := List.mem_map.1 hx
  split
  next h => exact (J ⟨(γ, τ'), h⟩).w252960 X hX
  next => exact h0

end w883580.Field.v690086.w003011
