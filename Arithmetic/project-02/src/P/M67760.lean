import P.M94421

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206

namespace w151380

theorem w523134 {K : Type} [Field K] {C : w285463 K} {x y : C.v294081} (h : x.v903378 = y.v903378) : x = y := by
  obtain ⟨e, he⟩ := w519636.w957780 K C
  refine e.injective (Subtype.ext (ValuationSubring.toSubring_injective ?_))
  rw [he, he, h]

theorem v513559 {X : Scheme.{0}} [IsIntegral X] {E K : Type} [Field E] [Field K] (σ : E →+* K) {n : ℕ}
    {q : Spec (.of E) ⟶ X} {s : Fin n → X.functionField} {a : Fin n → E} (h : v720516 q s a) :
    v720516 (spec σ ≫ q) s (σ ∘ a) := by
  obtain ⟨a0, u, hu⟩ := h
  refine ⟨fun e => a0 (funext fun i => σ.injective ((congrFun e i).trans (map_zero σ).symm)), u, fun i => ?_⟩
  exact (((w519636.w253152 X E q).2.2 K σ).2 _ _).2 ⟨_, hu i, rfl⟩

end w151380
open w151380

theorem w927788 (_h : w369971) : v232118 := by
  intro Φ m F K _ _ _ _ _ _ P w C p x ⟨E, _, _, _, σ, t, i, a, b, hi, w512847, ha, hb, hw⟩ hp hx
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have e : spec (algebraMap F K) = spec (algebraMap E K) ≫ spec (algebraMap F E) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact ψ.comp_algebraMap.symm
  have hp' : IsPullback p C.hom P.C.hom (spec (algebraMap E K) ≫ spec (algebraMap F E)) := e ▸ hp
  obtain ⟨j, hj, jp⟩ : ∃ j : C.X ⟶ σ.C.X, IsPullback j C.hom σ.C.hom (spec (algebraMap E K)) ∧ j ≫ σ.p = p :=
    ⟨_, hp'.of_right' σ.change, IsPullback.lift_fst _ _ _ _⟩
  have jp' : ∀ z, σ.p (j z) = p z := fun z => by rw [← jp, Scheme.Hom.comp_apply]
  obtain ⟨-, c, hc, -⟩ := (w519636.w842758 F K P.C).2 C p hp
  have one : ∀ y : C.v294081, p y.v903378 = P.x.v903378 → y = c P.x := fun y hy =>
    w523134 (show y.v903378 ∈ ({(c P.x).v903378} : Set C.X) from hc P.x ▸ hy)
  have ex : x = w177317.w129991 hj σ.x := (one x hx).trans (one _ (by
    rw [← jp', w177317.w683099 hj, σ.point])).symm
  have xj : x.1 ≫ j ≫ i = spec (algebraMap E K) ≫ σ.x.1 ≫ i := by
    rw [← Category.assoc, ← Category.assoc, ex]
    congr 1
    exact hj.lift_fst _ _ _
  refine ⟨_, j ≫ i, hj.paste_horiz hi, ?_, E, inferInstance, inferInstance, algebraMap E K, a, b, ?_, ?_, hw⟩
  · ext z
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, w512847, Set.mem_preimage, jp', Set.mem_preimage]
  · exact xj ▸ v513559 _ ha
  · exact xj ▸ v513559 _ hb

end w439130.v240138.w478512
