module
public import P.M22121

@[expose] public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry

private lemma w744372 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {W U : Y.Opens} (hWU : W ≤ U) (hP : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    w864268.w331436 P W (Y.presheaf.map (homOfLE hWU).op s) =
      w864268.w331436 P U s := by
  have w654338 : ⊤ ≤ P ⁻¹ᵁ U := fun y hy => hWU (hP hy)
  unfold w864268.w331436
  simp only [hP, w654338, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma w343770 {Y : Scheme} [IrreducibleSpace Y] {W U : Y.Opens}
    [Nonempty W] [Nonempty U] (hWU : W ≤ U) (s : Γ(Y, U)) :
    (Y.germToFunctionField W).hom (Y.presheaf.map (homOfLE hWU).op s) =
      (Y.germToFunctionField U).hom s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem w031483 : w188561 := by
  intro w359813 F _ A σ U t u N M hM hu hN n c f h V hV w536982 hf w107972 hsum
  choose w437932 w399732 s hs w401429 using w107972
  obtain ⟨z0, w333658⟩ := w536982
  let pt : Spec (.of ℂ) := default
  let x0 : A.toOver.left := (Additive.toMul (A.w679184 u N M z0)).left.base pt
  have hx0 : ∀ k, x0 ∈ w437932 k := fun k =>
    (w401429 k z0 w333658).1 (show pt ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
  let S : A.toOver.left.Opens :=
    ⟨⋂ k, (w437932 k : Set A.toOver.left), isOpen_iInter_of_finite fun k => (w437932 k).isOpen⟩
  obtain ⟨W, w752705, w833310, w328628⟩ := exists_isAffineOpen_mem_and_subset (U := S) (Set.mem_iInter.2 hx0)
  have hWU : ∀ k, W ≤ w437932 k := fun k x hx => Set.mem_iInter.1 (w328628 hx) k
  have w339715 : Nonempty W := ⟨⟨x0, w833310⟩⟩
  let s' : Fin n → Γ(A.toOver.left, W) := fun k =>
    A.toOver.left.presheaf.map (homOfLE (hWU k)).op (s k)
  let V' := V ∩ {z | ⊤ ≤ (Additive.toMul (A.w679184 u N M z)).left ⁻¹ᵁ W}
  have hcont : Continuous fun z : Fin A.dim → ℂ => N.mulVec (((M : ℂ)⁻¹) • z) :=
    Continuous.matrix_mulVec continuous_const (continuous_const_smul _)
  have w105372 : IsOpen V' := hV.inter ((hu.w357069 W 0).1.preimage hcont)
  have w353545 : z0 ∈ V' := by
    refine ⟨w333658, ?_⟩
    intro y _
    obtain rfl : y = pt := Subsingleton.elim (α := ↥(Spec (CommRingCat.of ℂ))) y pt
    exact w833310
  refine w359813 F A σ U t u N M hM hu hN W w339715 w752705 V' w105372 ⟨z0, w353545⟩ (fun z hz => hz.2) n c s'
    ?_ ?_
  · have w732136 : (fun k => (A.toOver.left.germToFunctionField W).hom (s' k)) = f :=
      funext fun k => (w343770 (hWU k) (s k)).trans (hs k)
    rw [w732136]
    exact hf
  · intro z hz
    calc ∑ k, c k * w864268.w331436 (Additive.toMul (A.w679184 u N M z)).left W (s' k)
        = ∑ k, c k * h k z := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(w401429 k z hz.1).2]
          exact congrArg (c k * ·) (w744372 _ (hWU k) hz.2 (s k))
      _ = 0 := hsum z hz.1

end w439130.w611278
