module
public import P.M58192
public import P.M78215

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w621177

theorem w303619 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → w354910 L) (s : w354910 L) (w388578 w400433 w989692 : ι → ℕ)
      [∀ i, NeZero (w388578 i)] [∀ i, NeZero (w400433 i)] [∀ i, NeZero (w989692 i)] (X : ∀ i, w131897 → w778835 E.w.D (w388578 i))
      (W : ∀ i, w131897 → w778835 E.w.D (w400433 i)) (D : ∀ i, w131897 → w778835 E.w.D (w989692 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.w323743 m (a i) (w388578 i)) →
      (∀ i, E.w323743 m (c i) (w400433 i)) → (∀ i, E.w323743 m s (w989692 i)) → E.w328791 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (c i)) → (∀ i, E.v886155 m r (w989692 i)) → (∀ i, E.v886155 m r (w400433 i)) →
      E.w295295 X → E.w295295 W → E.w295295 D → w369767 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      w357961.w080701.Indep (fun ω => ((fun i => X i ω), (fun i => W i ω))) (fun ω i => D i ω) →
      w530770 (E.S.v040221 (E.w158919 a w388578 X)) (E.S.v040221 (E.w158919 c w400433 W)) ≤
        w530770 (E.S.v040221 (E.w158919 a w388578 X ⊞₂ E.w158919 (fun _ => s) w989692 D)) (E.S.v040221 (E.w158919 c w400433 W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₀, h⟩ := w387129.w028005 (L := L) κ k
  refine ⟨k', c₀, ?_⟩
  intro E hE ι _ _ m r a c s w388578 w400433 w989692 _ _ _ X W D hcard hr hFa hFc hFs hRs _ w886503 _ hX hW hD hXD _
  exact h E hE m r a c s w388578 w400433 w989692 X W D hcard hr hFa hFc hFs hRs w886503 hX hW hD hXD

end w621177

end w920300.w541013

end
