module
public import P.M53833
public import P.M13246
public import P.M85469

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open IntermediateField

public theorem w033456 : w932747 := by
  classical
  intro K _ F _ _ s v
  refine ⟨w779133, fun g ⟨T, h⟩ => ?_⟩
  obtain ⟨y, hy⟩ := h.etale
  let E := adjoin w687479 (Set.range T)
  let t : Fin g → E := fun i => ⟨T i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin w687479 (Set.range t) = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have ev (P : MvPolynomial (Fin g) w687479) : algebraMap E F (MvPolynomial.aeval t P) = MvPolynomial.aeval T P :=
    (MvPolynomial.aeval_algebraMap_apply F t P).symm
  obtain ⟨pl, fr⟩ := K.w016596 w687479 E g t s s.v (v.comap (algebraMap E F)) (K.w179966 s).1 top fun P => by
    rw [← h.w290733 P, Valuation.comap_apply, ev]
  refine ⟨insert y (Finset.univ.image T), fun x hx => ?_, fun x _ hx => ?_⟩
  · obtain rfl | hx := Finset.mem_insert.1 hx
    · exact w707955.w350852 v (minpoly.monic hy.1) hy.2.2.1 (minpoly.aeval _ _)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact h.frame.mem i
  obtain ⟨a, b, hab, hb, e⟩ := (K.w049794 E F s v y pl hy).2 x hx
  refine w707955.w772695 v _ (fun z hz => ?_) (Subring.subset_closure (.inl (by simp)))
    (fun i => (hab i).1) (fun i => (hab i).2) hb e
  have mem : ∀ P : MvPolynomial (Fin g) w687479, (∀ d, s.v (P.coeff d) ≤ 1) → MvPolynomial.aeval T P ∈ Subring.closure
      ((insert y (Finset.univ.image T) : Finset F) ∪ algebraMap w687479 F '' {c | s.v c ≤ 1}) := fun P hP => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (Subring.subset_closure (.inr ⟨_, hP d, rfl⟩))
      (prod_mem fun i _ => pow_mem (Subring.subset_closure (.inl (by simp))) _)
  obtain ⟨P, Q, c, u, e'⟩ := fr z hz
  exact ⟨_, mem P fun d => (c d).1, _, mem Q fun d => (c d).2, ev Q ▸ u, by rw [← ev, ← ev, ← map_mul, e']⟩

end w439130.w611278.w561494
