import P.M65292
import P.M83040
import P.M22005

namespace w439130.w733592

open w439130.V w439130.V.w052580 w805626

theorem w714750 : w769395 := by
  intro w908336 w960514 k K _ _ _ _ Y Δ p m τ f hF
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : v440608 k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, v440608 k m τ (f i.succ) = g i • v440608 k m τ (f 0) := hgf
  set W : w187923 k K p m := PiTensorProduct.tprod K fun _ => w172914 k p τ with hW
  have w462571 : ∀ y, v440608 k m τ y = y • W := fun _ => rfl
  have w547309 : W ≠ 0 := fun h => h0 (by rw [w462571, h, smul_zero])
  have w029106 : f 0 ≠ 0 := fun h => h0 (by rw [w462571, h, zero_smul])
  have w596599 : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [w462571, w462571, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right w547309)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases w029106 (fun j => ?_) i
    rw [w596599 j]
    exact mul_ne_zero (hg.ne_zero j) w029106
  have w792287 : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [w596599 i, mul_div_cancel_right₀ _ w029106]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have w789970 : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := w732596 (⊥ : IntermediateField k K) (f i) fun O hO =>
        w190391 Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [w792287]
      exact div_mem (w789970 _) (w789970 _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (w960514 k K p).1 τ fun h => w547309 ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  have hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := fun i =>
    w732596 _ (f i) fun O hO =>
      w538785 w908336 w960514 Δ τ hτ (f i) O
        (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
        (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
  exact w894557 w908336 τ f hτ hf hfne

end w439130.w733592
