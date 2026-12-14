import P.M02876
set_option autoImplicit false

namespace w675311.W
open MvPolynomial w341306.w618655

theorem w788536 : v119115 → w087046 → v602443 → w640844 → v468098 → v717933 → w177987 := by
  rintro o - w727006 ⟨c, cc, hc⟩ cut ge
  refine ⟨c, cc, fun σ N n d a b K _ _ I l m => ?_⟩
  have w577489 : d ≤ c σ := ((Nat.le_add_left d N).trans l).trans (hc σ).1
  refine ⟨((w727006 N n K I).1 d a b m).2.2 _ w577489, fun O w269440 ⟨g, w942729⟩ => ⟨g, ?_⟩⟩
  have m' : w887255 n d a b (move g I) := (o.w298628 N n a b K I g).2 d m
  obtain ⟨J, w513829⟩ : ∃ J, J = (move g I).comap (map O.subtype) := ⟨_, rfl⟩
  have fg : (Submodule.restrictScalars O J ⊓ homogeneousSubmodule (Fin N) O (c σ)).FG :=
    Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous (c σ) := fun f => by rw [hG]; rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ J ∧ f.IsHomogeneous (c σ)} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  subst w513829
  obtain ⟨rk, on⟩ := (hc σ).2 N n d a b K O _ l m' w942729 q G w269440 e
  obtain ⟨sc, st⟩ := cut N n d a b K O _ w269440 m' w942729 q G (fun j => (g1 j).1) rk on
  refine ⟨fun f => ?_, w942729.integral, ge N n (c σ) a b K O _ w269440 (((w727006 N n K _).1 d a b m').2.2 _ w577489) w942729 q G (fun j => (g1 j).2)
    (((w727006 N n O _).2 w942729).2.2 inferInstance) sc st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm

end w675311.W
