import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

namespace w697108

theorem w221771 {s : ℕ} (e : Fin s ≃ Fin s) (h : Fin s → w687479) (i : Fin s) :
    ∏ j ∈ Finset.univ.erase i, h (e j) = ∏ j ∈ Finset.univ.erase (e i), h j := by
  have hm : (Finset.univ.erase i).map e.toEmbedding = Finset.univ.erase (e i) := by
    rw [Finset.map_erase, Finset.map_univ_equiv]; rfl
  rw [← hm, Finset.prod_map]; rfl

end w697108

theorem w762190 : w697108 := by
  intro hp V hRT F K _ _ _ _ _ _ n C X s N b u hP hu η hη w667592
  have w132183 := hRT F K n C X s N b hP
  have w890316 : C.v542217 F (η * v809484 X b) := fun γ h => by rw [map_mul, w667592 γ h, w132183.1 γ h]
  have hIs : w101466 X (η * v809484 X b) := (V.traceForm w687479 K X s b hP.branch η hη).1
  apply (hp.plain F).2.2.1
  intro γ
  choose τ hτ using hP.points.w050415 γ
  have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
  let e : Fin s ≃ Fin s := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have w428092 := w132183.2 _ w890316 hIs γ
  have w000881 : ∀ c, γ ((v159054 X (η * v809484 X b)).eval c) = (v159054 X (η * v809484 X b)).eval (γ c) := fun c => by
    conv_rhs => rw [← w428092]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (γ : w687479 →+* w687479) c).symm
  have hu' : ∀ i, γ (u i) = u (τ i) := fun i => hu γ i (τ i) (hτ i)
  unfold v908891
  rw [map_sum]
  simp only [map_div₀, map_mul, map_prod, map_sub, w000881, hτ, hu']
  refine Fintype.sum_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => ?_)
  congr 1
  exact w697108.w221771 e (fun j => b (τ i) - b j) i

end w439130.w893729.v010040
