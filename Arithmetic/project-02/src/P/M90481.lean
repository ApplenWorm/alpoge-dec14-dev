import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w715147

open MvPolynomial

theorem w193376 {A : Type} [CommRing A] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin (n + 1)) A) :
    w094155 f (MvPolynomial.X 0) = (Matrix.of fun i j : Fin n => pderiv j.succ (f i)).det := by
  rw [w094155, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [pderiv_X, Fin.succ_ne_zero, Fin.succAbove_zero]
  rfl

theorem w867373 {ι σ : Type} [Finite ι] [Finite σ] (m : σ → ι)
    (hm : Function.Injective m) (hc : Nat.card ι = Nat.card σ + 1) :
    ∃ e : Fin (Nat.card σ + 1) ≃ ι,
      ∀ j, e j.succ = m ((Finite.equivFin σ).symm j) := by
  have hns : ¬ Function.Surjective m := fun hs => by
    have := Nat.card_le_card_of_surjective m hs
    omega
  obtain ⟨k, hk⟩ : ∃ k, k ∉ Set.range m := by
    by_contra h
    exact hns fun k => not_not.mp fun h' => h ⟨k, h'⟩
  let g : Option σ → ι := fun o => o.elim k m
  have hg : Function.Injective g := by
    intro a b hab
    cases a <;> cases b <;> simp only [g, Option.elim] at hab
    · rfl
    · exact absurd ⟨_, hab.symm⟩ hk
    · exact absurd ⟨_, hab⟩ hk
    · rw [hm hab]
  have hb : Function.Bijective g := hg.bijective_of_nat_card_le (by simp [hc])
  refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr (Finite.equivFin σ).symm).trans
    (Equiv.ofBijective g hb)), fun j => ?_⟩
  simp only [Equiv.trans_apply, finSuccEquiv_succ, Equiv.ofBijective_apply]
  rfl

end w715147

theorem w330323 : w299730 := by
  intro _ w513829 A B _ _ _ hS
  obtain ⟨ι, σ, _, _, P, hP⟩ := hS.out
  have hc : Nat.card ι = Nat.card σ + 1 := by
    have := P.card_relations_le_card_vars_of_isFinite
    simp only [Algebra.Presentation.dimension] at hP
    omega
  obtain ⟨e, he⟩ := w715147.w867373 P.map P.map_inj hc
  let Q := P.reindex e (Finite.equivFin σ).symm
  obtain ⟨δ, hδ⟩ := w513829 A B (Nat.card σ) Q.toPresentation
  refine ⟨δ, ⟨_, _, hδ⟩, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨Q.val 0, rfl⟩) ?_⟩
  have w428092 : ∀ i, Q.map i = i.succ := fun i => by
    simp [Q, Algebra.PreSubmersivePresentation.reindex_map, Equiv.symm_apply_eq, he]
  have h0 : Q.val 0 =
      MvPolynomial.aeval Q.val (MvPolynomial.X 0 : MvPolynomial (Fin (Nat.card σ + 1)) A) := by
    simp
  rw [h0, hδ, w715147.w193376]
  convert Q.jacobian_isUnit using 1
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    Algebra.Generators.algebraMap_apply, ← Matrix.det_transpose]
  congr 2
  ext i j
  simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, w428092]

end w439130.w285463.v861911
