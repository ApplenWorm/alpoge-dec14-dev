import P.M12723

namespace w439130.v861911.v084879

open MvPolynomial Module

namespace w132806

variable {F : Type} [Field F]

def w070804 (g : Fin 3 → F) : (Fin 3 → F) →ₗ[F] F :=
  ∑ l, g l • LinearMap.proj l

theorem w339396 (g v : Fin 3 → F) : w070804 g v = ∑ l, g l * v l := by
  simp [w070804, LinearMap.sum_apply]

theorem w767494 {g : Fin 3 → F} (hg : g ≠ 0) : finrank F (LinearMap.ker (w070804 g)) ≤ 2 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (w070804 g)
  rw [Module.finrank_fin_fun] at hsum
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hg
  have w713276 : LinearMap.range (w070804 g) ≠ ⊥ := by
    intro h
    have hmem : w070804 g (Pi.single c 1) ∈ LinearMap.range (w070804 g) := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, w339396] at hmem
    simp [Pi.single_apply] at hmem
    exact hc hmem
  have hpos : 0 < finrank F (LinearMap.range (w070804 g)) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact w713276 (Submodule.finrank_eq_zero.mp h0)
  omega

theorem w866290 {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : w778724 Λ G) (hz : z ≠ 0) (h0 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have key : ∀ p : MvPolynomial (Fin 3) F,
      aeval (algebraMap F (AlgebraicClosure F) ∘ z) p = algebraMap F (AlgebraicClosure F) (eval z p) := by
    intro p
    rw [aeval_def, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  have hP : algebraMap F (AlgebraicClosure F) ∘ z ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congrFun h i
    simpa using this
  obtain ⟨c, hc, -⟩ := hG _ hP (by rw [key, h0, map_zero])
  intro h
  apply hc
  rw [key, congrFun h c, Pi.zero_apply, map_zero]

end w132806

open w132806 in
theorem w968926 : w132806 := by
  intro N F _ Λ G z q y hhom hG h0 htan hli
  have hz : z ≠ 0 := by
    have := hli.ne_zero 0
    simpa using this
  set g : Fin 3 → F := fun i => eval z (pderiv i G) with hg
  have hgne : g ≠ 0 := w866290 hG hz h0
  have hmem : ∀ i, (Fin.cons z y : Fin (q + 1) → Fin 3 → F) i ∈ LinearMap.ker (w070804 g) := by
    intro i
    rw [LinearMap.mem_ker, w339396]
    refine Fin.cases ?_ (fun j => ?_) i
    · have w280543 := congrArg (eval z) hhom.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, map_nsmul, h0, smul_zero] at w280543
      simpa [hg, mul_comm] using w280543
    · have := htan j ()
      simpa [hg, mul_comm, coe_aeval_eq_eval] using this
  let v : Fin (q + 1) → LinearMap.ker (w070804 g) := fun i => ⟨_, hmem i⟩
  have w573381 : LinearIndependent F v := by
    apply LinearIndependent.of_comp (LinearMap.ker (w070804 g)).subtype
    exact hli
  have hcard := w573381.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have := w767494 hgne
  omega

end w439130.v861911.v084879
