import Mathlib
set_option autoImplicit false

noncomputable section
namespace w341306.w776185.w031424
open MvPolynomial MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {μ : Measure (Fin n → ℂ)} {m : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Module.End ℂ S}

theorem v908891 {u v : S} (h : ∀ α β : Fin n →₀ ℕ, Integrable (fun x : Fin n → ℂ => ∏ i, (x i ^ α i * conj (x i) ^ β i)) μ ∧
    ⟪m (monomial β 1) v, m (monomial α 1) u⟫_ℂ = (∫ x, ∏ i, (x i ^ α i * conj (x i) ^ β i) ∂μ) * ⟪v, u⟫_ℂ) (P Q : MvPolynomial (Fin n) ℂ) :
    Integrable (fun x => eval x Q * conj (eval x P)) μ ∧ ⟪m P v, m Q u⟫_ℂ = (∫ x, eval x Q * conj (eval x P) ∂μ) * ⟪v, u⟫_ℂ := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, LinearMap.add_apply, inner_add_left]
    exact ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2, add_mul]⟩
  | monomial β b =>
    induction Q using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_mul, LinearMap.add_apply, inner_add_right]
      exact ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2, add_mul]⟩
    | monomial α a =>
      have e : ∀ x : Fin n → ℂ, eval x (monomial α a) * conj (eval x (monomial β b)) = a * conj b * ∏ i, (x i ^ α i * conj (x i) ^ β i) := fun x => by
        simp only [eval_monomial, Finsupp.prod_pow, map_mul, map_prod, map_pow, Finset.prod_mul_distrib]
        ring
      have s : ∀ (γ : Fin n →₀ ℕ) (c : ℂ), m (monomial γ c) = c • m (monomial γ 1) := fun γ c => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
      simp only [e]
      refine ⟨(h α β).1.const_mul _, ?_⟩
      rw [integral_const_mul, s α, s β, LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, (h α β).2]
      ring

theorem w225675 {m' : MvPolynomial (Fin n) ℂ → Module.End ℂ S} (adj : ∀ g u v, ⟪m g u, v⟫_ℂ = ⟪u, m' g v⟫_ℂ) (cm : ∀ g h, Commute (m g) (m' h)) {s : ℕ}
    (g h : Fin s → MvPolynomial (Fin n) ℂ) (v : Fin s → S) (pr : ∀ a b P Q, Integrable (fun x => eval x Q * conj (eval x P)) μ ∧
      ⟪m P (v a), m Q (v b)⟫_ℂ = (∫ x, eval x Q * conj (eval x P) ∂μ) * ⟪v a, v b⟫_ℂ) : ∃ f : (Fin n → ℂ) → ℝ, (∀ x, 0 ≤ f x) ∧ ∀ P,
    Integrable (fun x => ‖eval x P‖ ^ 2 * f x) μ ∧ ‖m P (∑ a, m (g a) (m' (h a) (v a)))‖ ^ 2 = ∫ x, ‖eval x P‖ ^ 2 * f x ∂μ := by
  have adj' : ∀ g u v, ⟪m' g u, v⟫_ℂ = ⟪u, m g v⟫_ℂ := fun g u v => by rw [← inner_conj_symm, ← adj, inner_conj_symm]
  have c : ∀ g h u, m g (m' h u) = m' h (m g u) := fun g h u => LinearMap.congr_fun (cm g h) u
  have mm : ∀ g h u, m g (m h u) = m (g * h) u := fun g h u => by rw [map_mul]; rfl
  have sq : ∀ w : S, ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := fun w => (Complex.ofReal_pow _ _).trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm
  refine ⟨fun x => ‖∑ a, (eval x (g a) * conj (eval x (h a))) • v a‖ ^ 2, fun _ => sq_nonneg _, fun P => ?_⟩
  have e : ∀ x, ((‖eval x P‖ ^ 2 * ‖∑ a, (eval x (g a) * conj (eval x (h a))) • v a‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, eval x (h a * (P * g b)) * conj (eval x (h b * (P * g a))) * ⟪v a, v b⟫_ℂ := fun x => by
    rw [Complex.ofReal_mul, sq, Complex.ofReal_pow, ← Complex.mul_conj', sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [inner_smul_left, inner_smul_right, map_mul, Complex.conj_conj]
    ring
  have i := fun a b => (pr a b (h b * (P * g a)) (h a * (P * g b))).1.mul_const ⟪v a, v b⟫_ℂ
  have i' := fun a => integrable_finsetSum Finset.univ fun b _ => i a b
  refine ⟨(integrable_finsetSum Finset.univ fun a _ => i' a).re.congr (.of_forall fun x => (congrArg Complex.re (e x).symm).trans (Complex.ofReal_re _)),
    Complex.ofReal_injective ?_⟩
  rw [← integral_complex_ofReal]
  simp only [e]
  rw [integral_finsetSum _ fun a _ => i' a]
  rw [sq, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => i a b, inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_mul_const, ← (pr a b _ _).2, mm, mm, c, c, adj', c, ← adj, mm, mm]

theorem v202846 {f : (Fin n → ℂ) → ℝ} {u : S} (w085608 : ∀ x, 0 ≤ f x) (e : ∀ P, Integrable (fun x => ‖eval x P‖ ^ 2 * f x) μ ∧ ‖m P u‖ ^ 2 = ∫ x, ‖eval x P‖ ^ 2 * f x ∂μ)
    {g : MvPolynomial (Fin n) ℂ} {h : Fin n → MvPolynomial (Fin n) ℂ} {a b : ℝ} (le : ∀ x, ‖eval x g‖ ^ 2 ≤ a * ∑ i, ‖eval x (h i)‖ ^ 2 + b) :
    ‖m g u‖ ^ 2 ≤ a * ∑ i, ‖m (h i) u‖ ^ 2 + b * ‖m 1 u‖ ^ 2 := by
  have i := (integrable_finsetSum Finset.univ fun i _ => (e (h i)).1).const_mul a
  simp only [(e _).2]
  rw [← integral_finsetSum _ fun i _ => (e (h i)).1, ← integral_const_mul, ← integral_const_mul, ← integral_add i ((e 1).1.const_mul b)]
  refine integral_mono (e g).1 (i.add ((e 1).1.const_mul b)) fun x => (mul_le_mul_of_nonneg_right (le x) (w085608 x)).trans_eq ?_
  simp only [← Finset.sum_mul, map_one, norm_one]
  ring
end w341306.w776185.w031424
