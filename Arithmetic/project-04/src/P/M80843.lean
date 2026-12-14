module
public import P.M20275

@[expose] public section

namespace w387988.v622112

open w387988 w351061 NumberField Module Matrix
open scoped MatrixGroups Classical

private noncomputable def w612997 {F : Type} [Field F] {W : WeierstrassCurve F} :
    w316265 W → AlgebraicClosure F
  | .zero => 0
  | .some x _ _ => x

private noncomputable def w202729 {F : Type} [Field F] {W : WeierstrassCurve F} :
    w316265 W → AlgebraicClosure F
  | .zero => 0
  | .some _ y _ => y

private theorem w183216 {F : Type} [Field F] {W : WeierstrassCurve F}
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : w316265 W)
    (hx : σ (w612997 P) = w612997 P) (hy : σ (w202729 P) = w202729 P) : w465311 W σ P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [w612997, w202729] at hx hy
    simp only [w465311, WeierstrassCurve.Affine.Point.map_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hx, hy⟩

theorem w732240 {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ w316265 W} (he : w900482 W p e) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      E.fixingSubgroup ≤ (w951080 he).ker := by
  set S : Set (AlgebraicClosure F) :=
    Set.range (fun v => w612997 (e v)) ∪ Set.range (fun v => w202729 (e v))
  have hS : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  refine ⟨IntermediateField.adjoin F S,
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, ?_⟩
  intro σ hσ
  have hfix : ∀ x ∈ S, σ x = x := fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x (IntermediateField.subset_adjoin F S hx)
  have w167635 : ∀ v, w465311 W σ (e v) = e v := fun v =>
    w183216 σ (e v) (hfix _ (Or.inl ⟨v, rfl⟩)) (hfix _ (Or.inr ⟨v, rfl⟩))
  have h1 : w951080 he σ = 1 := w885260 he fun v => by simpa using w167635 v
  exact h1

end w387988.v622112
