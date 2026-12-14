import P.M31693
import P.M75216

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w296983
open MvPolynomial Complex Metric Filter Topology Function Set
variable {R : ℕ}

theorem v964276 {ε : ℝ} (a : ℕ) : ∀ (q : MvPolynomial (Fin a) ℂ) (f : V a → ℂ) (B : ℝ), q ≠ 0 → q.totalDegree ≤ R →
    (∀ m, q.coeff m ≠ 0 → 1 ≤ ε * ‖q.coeff m‖) → 0 ≤ ε → DifferentiableOn ℂ f (w544874 1000 a) → (∀ y ∈ w544874 1000 a, ‖eval y q * f y‖ ≤ B) →
    ∀ y ∈ w544874 900 a, ‖f y‖ * ∏ j, ‖y j‖ ^ R ≤ ε * ((1000 ^ R) ^ a * B) := by
  induction a with
  | zero =>
    intro q f B n _ c e _ h y _
    have := h y fun j => j.elim0
    rw [q.eq_C_of_isEmpty] at n this
    rw [eval_C, norm_mul] at this
    have := c 0 (C_ne_zero.1 n)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, one_mul]
    nlinarith [norm_nonneg (f y)]
  | succ a ih =>
    intro q f B n l c e d h y m
    have n' := Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (finSuccEquiv ℂ a).injective).2 n)
    have l' := (totalDegree_coeff_finSuccEquiv_add_le q _ n').trans l
    have s : ∀ t : ℂ, t ≠ 0 ∧ ‖t‖ < 1000 → ∀ z ∈ w544874 1000 a, (Fin.cons t z : V (a + 1)) ∈ w544874 1000 (a + 1) := fun t i z k => Fin.cases i k
    have := ih _ (fun z => y 0 ^ R * f (Fin.cons (y 0) z)) _ n' (le_self_add.trans l')
      (fun k => by rw [Polynomial.leadingCoeff, finSuccEquiv_coeff_coeff]; exact c _) e
      (.const_mul (d.comp (differentiable_pi.2 (Fin.cases (differentiable_const _) differentiable_apply)).differentiableOn
        (s _ ⟨(m 0).1, by linarith [(m 0).2]⟩)) _)
      (fun z k => (congrArg (‖· * _‖) (Polynomial.coeff_map (eval z) _).symm).trans_le (w632657 (g := fun t => f (Fin.cons t z))
        Polynomial.natDegree_map_le (le_add_self.trans l') (m 0) (d.comp (differentiable_pi.2 (Fin.cases differentiable_id
          fun _ => differentiable_const _)).differentiableOn fun t i => s t i z k) fun t i => eval_eq_eval_mv_eval' z t q ▸ h _ (s t i z k)))
      (Fin.tail y) fun i => m i.succ
    rw [Fin.cons_self_tail, norm_mul, norm_pow] at this
    rw [Fin.prod_univ_succ, pow_succ, mul_assoc _ _ B, mul_left_comm, ← mul_assoc]
    exact this
end w399838.v999912.w296983
