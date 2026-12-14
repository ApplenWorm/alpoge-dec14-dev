import P.M93984
import P.M51114
import P.M47885
set_option autoImplicit false

namespace w675311.B
open MvPolynomial Module

theorem w516665 : w639336 → w737261 → w113691 → w234124 → w929434 := by
  intro o w733344 hy w582664 N n d K J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw w507285 tr w309973
  obtain ⟨t, χ, t1, t2, w823203⟩ := hy n p _ R' _ tr w309973
  obtain ⟨T, w298886, hT⟩ := w582664 N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) w507285 t1 w823203
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := w298886.to_subtype
  obtain ⟨v, w573381⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, r₀, u0, h⟩ := o.w946033 K (AlgebraicClosure K) ι (Fin p ⊕ Option T) y
    (Sum.elim (fun a => algebraMap K _ (τ a)) fun a => a.elim v Subtype.val) top
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => o.w707298 p (r * r₀) (.X - .C (χ.coeff α))
  refine ⟨r * r₀ + χ.totalDegree + 1 + ∑ α ∈ χ.support, c α, fun F _ _ y' H hr H1 hy' n0 sz ⟨_, R, _, _, x₁, g1, _, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, w377402, hP⟩ := h F y' hy' (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  obtain ⟨μ, ν, e1, e2, w694113, w033666⟩ := w038967.w844287 (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0)
    (fun a => w377402 (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, w526082⟩, up⟩ := (w733344 N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 L (algebraMap F L)
  have w731638 := (up R₂ j g2 w526082).1
  have w574061 : w910061 ψ (w910061 μ G) = w910061 (algebraMap F L) (v892529 G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have w727708 : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) w694113)
  obtain ⟨t', w747348, w583709⟩ := hT A (w910061 μ G) (map ν χ) L R₂ ψ _ (fun z m => w377402 (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) w727708 (w574061.symm ▸ w731638)
  refine ⟨L, R₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, t', _, fL.trans (by omega), w731638, w747348,
    ne_zero_iff.2 ⟨β, ?_⟩, w583709, le_trans (Finset.sup_mono ((support_map_subset _ _).trans (support_map_subset _ _)))
      (show χ.totalDegree ≤ _ by omega), fun α => ?_⟩
  · rw [← w727708, coeff_map] at w573381
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, w377402 (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext w573381)).trans (map_one ψ)))
  rw [map_map, w033666, coeff_map]
  by_cases a : α ∈ χ.support
  · exact w341306.w782715.up (hc α L (fun i => algebraMap F L (aeval y' (w i) / aeval y' u₀)) _ H fL H1
      (fun i => ((o.w988942 F _).2.2 L H).1.2 (sz i)) (by rw [Polynomial.leadingCoeff_X_sub_C, map_one]; exact one_ne_zero)
      (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]))
      (w341306.w782715.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ _)))
  · rw [notMem_support_iff.1 a, map_zero]
    exact w341306.w782715.up w341306.w782715.v665726 (w341306.w782715.v122109 H1 (by omega))

end w675311.B
