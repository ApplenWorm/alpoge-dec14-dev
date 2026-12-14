import Mathlib

set_option autoImplicit false
namespace w399838.w881619.w523430
open MvPolynomial Matrix
variable {τ Q : Type}
theorem v236714 [Fintype τ] [Fintype Q] {u v : Q → τ → ℂ} {c : ℂ} (c0 : c ≠ 0) (n : ∀ q, v q ≠ 0)
    (h : ∀ x : τ → Fin (Fintype.card Q + 1), ∏ q, ∑ a, ((x a).1 : ℂ) * u q a = c * ∏ q, ∑ a, ((x a).1 : ℂ) * v q a) (q₀ : Q) :
    ∃ (q : Q) (s : ℂ), s ≠ 0 ∧ ∀ a, u q₀ a = s * v q a := by
  classical
  have hm : ∀ u : Q → τ → ℂ, (∏ q, ∑ a, C (u q a) * X a : MvPolynomial τ ℂ).IsHomogeneous (Fintype.card Q) := fun u => by
    simpa using IsHomogeneous.prod Finset.univ _ 1 fun q _ => IsHomogeneous.sum Finset.univ _ 1 fun a _ => isHomogeneous_C_mul_X (u q a) a
  have e := eq_zero_of_eval_zero_at_prod_finset _ (fun _ => Finset.univ.image fun i : Fin (Fintype.card Q + 1) => (i.1 : ℂ))
    (fun a => ((degreeOf_le_totalDegree _ a).trans ((hm u).sub ((hm v).C_mul c)).totalDegree_le).trans_lt (by
      rw [Finset.card_image_of_injective _ fun _ _ e => Fin.ext (Nat.cast_injective e)]; simp)) fun x m => by
      choose y _ e using fun a => Finset.mem_image.1 (m a)
      simpa [← e, sub_eq_zero, mul_comm] using h y
  let l : (τ → ℂ) → (τ → ℂ) →ₗ[ℂ] ℂ := fun w => dotProductBilin ℂ ℂ w
  obtain ⟨q, t⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun q => (l (v q)).ker.comap (l (u q₀)).ker.subtype)
    (Set.eq_univ_of_forall fun x => by
      have := congrArg (eval x.1) e
      simp only [map_sub, map_mul, map_prod, map_sum, eval_C, eval_X, map_zero] at this
      rw [Finset.prod_eq_zero (f := fun q => ∑ a, u q a * x.1 a) (Finset.mem_univ q₀) x.2, zero_sub,
        neg_eq_zero, mul_eq_zero_iff_left c0, Finset.prod_eq_zero_iff] at this
      exact Set.mem_iUnion.2 (this.imp fun _ z => z.2))
  obtain ⟨s, w⟩ := Submodule.mem_span_singleton.1 (Set.range_const (ι := Unit) (c := l (u q₀)) ▸ mem_span_of_iInf_ker_le_ker
    (L := fun _ : Unit => l (u q₀)) (K := l (v q)) fun x m =>
      (Submodule.eq_top_iff'.1 t ⟨x, (Submodule.mem_iInf _).1 m ()⟩ :))
  replace w : ∀ a, s * u q₀ a = v q a := fun a => by simpa [l] using LinearMap.congr_fun w (Pi.single a 1)
  have s0 : s ≠ 0 := fun z => n q (funext fun a => by rw [← w, z, zero_mul]; rfl)
  exact ⟨q, _, inv_ne_zero s0, fun a => (eq_inv_mul_iff_mul_eq₀ s0).2 (w a)⟩
theorem w701572 (σ : ℂ ≃+* ℂ) {P : MvPolynomial τ ℂ} {j : ℕ} (p : P.IsHomogeneous j) (h : ∀ m ∈ P.support, σ (P.coeff m) = P.coeff m)
    {x y : τ → ℂ} {s : ℂ} (e : ∀ i, σ (x i) = s * y i) : σ (eval x P) = s ^ j * eval y P := by
  rw [eval_eq, eval_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m u => ?_
  simp only [map_mul, map_prod, map_pow, h m u, e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show ∑ i ∈ m.support, m i = j from by_contra fun z => mem_support_iff.1 u (p.coeff_eq_zero z), mul_left_comm]
theorem w574054 (σ : ℂ ≃+* ℂ) {ζ : ℂ} (h : σ ζ = ζ) (x : τ → ℂ) (P : MvPolynomial (Option τ) ℤ) :
    aeval (fun o => o.elim ζ (σ ∘ x)) P = σ (aeval (fun o => o.elim ζ x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P T a b => simp only [map_add, a, b]
  | mul_X P o a => cases o <;> simp [a, h]
end w399838.w881619.w523430
