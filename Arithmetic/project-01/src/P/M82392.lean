import P.M42699
set_option autoImplicit false

noncomputable section

open MvPolynomial Matrix
open scoped InnerProductSpace

namespace w341306.w776185

namespace w672972

theorem w455305 {V W : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (A B : V →ₗ[ℂ] W)
    (S : Submodule ℂ V) (h : ∀ x ∈ S, ‖A x‖ = ‖B x‖) {x y : V} (hx : x ∈ S) (hy : y ∈ S) : ⟪A x, A y⟫_ℂ = ⟪B x, B y⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [← map_smul, ← map_add, ← map_sub]
  rw [h _ (add_mem hx hy), h _ (sub_mem hx hy), h _ (sub_mem hx (S.smul_mem _ hy)), h _ (add_mem hx (S.smul_mem _ hy))]

theorem gen {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ → Prop)
    (h : ∀ g : ℂ → Matrix (Fin n) (Fin n) ℂ, (∀ i j, Differentiable ℂ fun t => g t i j) → (∀ t, IsUnit (g t)) → g 0 = 1 → P (g 1))
    (hm : ∀ A B, IsUnit A → P A → P B → P (A * B)) (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M) : P M := by
  have u : ∀ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A ↔ A.det ≠ 0 := fun A => (isUnit_iff_isUnit_det A).trans isUnit_iff_ne_zero
  refine diagonal_transvection_induction_of_det_ne_zero P M ((u M).1 hM) (fun D hD => ?_) (fun t => ?_)
    fun A B a _ pa pb => hm A B ((u A).2 a) pa pb
  · rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
    have e : (diagonal fun i => Complex.exp (1 * Complex.log (D i))) = diagonal D :=
      congrArg diagonal (funext fun i => by rw [one_mul, Complex.exp_log (hD i (Finset.mem_univ i))])
    rw [← e]
    refine h (fun s => diagonal fun i => Complex.exp (s * Complex.log (D i))) (fun i j => ?_) (fun s => (u _).2 ?_) ?_
    · simp only [diagonal_apply]
      split_ifs
      · fun_prop
      · fun_prop
    · rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => Complex.exp_ne_zero _
    · simp
  · have e : transvection t.i t.j (1 * t.c) = t.toMatrix := by
      rw [one_mul]
      rfl
    rw [← e]
    refine h (fun s => transvection t.i t.j (s * t.c)) (fun i j => ?_) (fun s => (u _).2 ?_) ?_
    · simp only [transvection, Matrix.add_apply, Matrix.single, Matrix.of_apply]
      split_ifs
      · fun_prop
      · fun_prop
    · rw [det_transvection_of_ne _ _ t.hij]
      exact one_ne_zero
    · simp

end w672972

theorem w315818 : w024822 → w770616 → v306242 := by
  intro sl w912599 n d r c θ hd hm hs F ξ w005195 g hF hξ w474137
  have key := w672972.gen (fun A => ∀ F ξ : w704041 n, w232148 d F → ξ.IsHomogeneous d → ‖θ (subst A F) (subst A ξ)‖ = ‖θ F ξ‖)
    (fun γ a b e F ξ hF hξ => by
      rw [w912599 n d r c θ hd hm hs γ F ξ a b hF hξ, e, (sl ℂ n d 1 1 F).1, (sl ℂ n d 1 1 ξ).1])
    (fun A B a pa pb F ξ hF hξ => by
      rw [← (sl ℂ n d B A F).2.1, ← (sl ℂ n d B A ξ).2.1,
        pb _ _ ⟨(sl ℂ n d A A F).2.2.1 hF.1, (sl ℂ n d A A F).2.2.2.1 a hF.2⟩ ((sl ℂ n d A A ξ).2.2.1 hξ), pa F ξ hF hξ])
    g.val g.isUnit F
  exact w672972.w455305 (θ (subst g.val F) ∘ₗ (aeval fun i => ∑ j, C (g.val i j) * X j : w704041 n →ₐ[ℂ] w704041 n).toLinearMap) (θ F)
    (homogeneousSubmodule (Fin n) ℂ d) (fun x hx => key x hF hx) hξ w474137

end w341306.w776185
