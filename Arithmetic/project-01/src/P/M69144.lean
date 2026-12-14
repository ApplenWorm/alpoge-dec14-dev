import Mathlib
set_option autoImplicit false

namespace w675311.w311857
open MvPolynomial Matrix
open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem w455305 {p : ℕ} {x y : Fin p → H} (h : ∀ v : Fin p → ℂ, ‖∑ i, v i • x i‖ = ‖∑ i, v i • y i‖) : gram ℂ x = gram ℂ y := by
  have k : ∀ S T : (Fin p → ℂ) →ₗ[ℂ] H, (∀ v, ‖S v‖ = ‖T v‖) → ∀ a b, ⟪S a, S b⟫_ℂ = ⟪T a, T b⟫_ℂ := fun S T h a b => by
    simp only [inner_eq_sum_norm_sq_div_four, ← map_smul, ← _root_.map_add, ← _root_.map_sub, h]
  ext i j
  simpa using k (Fintype.linearCombination ℂ x) (Fintype.linearCombination ℂ y) h (Pi.single i 1) (Pi.single j 1)
theorem v122109 (x : Fin 1 → H) : (gram ℂ x).det.re = ‖x 0‖ ^ 2 := by
  rw [det_fin_one, gram_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _
variable {N : ℕ} {A J : Type} [CommRing A] (ψ : A →+* ℂ) (g : GL (Fin N) A)
theorem v409239 : (g.val.map ψ).det ≠ 0 := (ψ.map_det g.val).symm.trans_ne (((isUnit_iff_isUnit_det _).1 g.isUnit).map ψ).ne_zero
theorem v990159 {G G' : J → MvPolynomial (Fin N) A} (h : Submodule.span A (Set.range G') =
    Submodule.span A (Set.range fun β => (aeval (fun i => ∑ j, C (g.val i j) * X j) (G β) : MvPolynomial (Fin N) A))) (x : Fin N → ℂ) :
    (x ≠ 0 ∧ ∀ β, eval x (MvPolynomial.map ψ (G' β)) = 0) ↔ g.val.map ψ *ᵥ x ≠ 0 ∧ ∀ β, eval (g.val.map ψ *ᵥ x) (MvPolynomial.map ψ (G β)) = 0 := by
  have k : ∀ u : J → MvPolynomial (Fin N) A, Submodule.span A (Set.range u) ≤ (RingHom.ker (eval₂Hom ψ x)).restrictScalars A ↔ ∀ β, eval₂Hom ψ x (u β) = 0 :=
    fun u => Submodule.span_le.trans Set.range_subset_iff
  have e : ∀ f : MvPolynomial (Fin N) A, eval₂Hom ψ x (aeval (fun i => ∑ j, C (g.val i j) * X j) f) = eval₂ ψ (g.val.map ψ *ᵥ x) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f f' a b => rw [_root_.map_add, _root_.map_add, a, b, eval₂_add]
    | mul_X f i a =>
      rw [_root_.map_mul, _root_.map_mul, a, eval₂_mul, eval₂_X, aeval_X, map_sum]
      simp [mulVec, dotProduct]
  refine and_congr (not_congr ⟨fun z => by rw [z, mulVec_zero], eq_zero_of_mulVec_eq_zero (v409239 ψ g)⟩) ?_
  simp only [eval_map, ← e]
  exact (k G').symm.trans (h ▸ k _)
end w675311.w311857
