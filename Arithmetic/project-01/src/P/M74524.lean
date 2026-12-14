import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w478512
open MvPolynomial

theorem w145791 {σ : Type} [Fintype σ] {φ : MvPolynomial σ ℂ} {n : ℕ} (h : φ.IsHomogeneous n) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) φ = c ^ n * eval x φ := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = n := by
    have h2 := h (mem_support_iff.1 hd)
    rw [← h2, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem w369134 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℂ) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) P = ∑ n ∈ Finset.range (P.totalDegree + 1), c ^ n * eval x (homogeneousComponent n P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ => w145791 (homogeneousComponent_isHomogeneous n P) c x

theorem w880123 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℂ) (x : σ → ℂ) (h : ∀ c : ℂ, eval (c • x) P = 0) :
    ∀ n ∈ Finset.range (P.totalDegree + 1), eval x (homogeneousComponent n P) = 0 := by
  intro n hn
  let p : Polynomial ℂ :=
    ∑ m ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial m (eval x (homogeneousComponent m P))
  have hp : p = 0 := by
    refine Polynomial.funext fun c => ?_
    rw [Polynomial.eval_zero, ← h c, w369134, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [Polynomial.eval_monomial, mul_comm]
  have h1 : p.coeff n = eval x (homogeneousComponent n P) := by
    rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single n]
    · exact Polynomial.coeff_monomial_same _ _
    · intro m _ hm
      rw [Polynomial.coeff_monomial, if_neg hm]
    · intro h'
      exact absurd hn h'
  rw [← h1, hp, Polynomial.coeff_zero]

theorem w006037 {σ E : Type} [Fintype σ] (γ : E → σ → ℂ) (y : σ → ℂ)
    (hy : ∀ P : MvPolynomial σ ℂ, (∃ n, P.IsHomogeneous n) → (∀ z, eval (γ z) P = 0) → eval y P = 0)
    (P : MvPolynomial σ ℂ) (hP : ∀ z (c : ℂ), eval (c • γ z) P = 0) (c : ℂ) : eval (c • y) P = 0 := by
  rw [w369134]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [hy _ ⟨n, homogeneousComponent_isHomogeneous n P⟩ fun z => w880123 P (γ z) (hP z) n hn, mul_zero]

theorem w510774 {σ : Type} (m : MvPolynomial (Σ _ : Unit, σ) ℂ) (c : Unit → ℂ) (y : σ → ℂ) :
    eval₂ (RingHom.id ℂ) (fun x : Σ _ : Unit, σ => c x.1 * y x.2) m =
      eval (c () • y) (rename (fun x : Σ _ : Unit, σ => x.2) m) := by
  rw [eval_rename]
  rfl

theorem w082161 {E I I' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype I']
    {α : E → I → ℂ} {β : E → I' → ℂ} (ha : Differentiable ℂ α) (hb : Differentiable ℂ β) :
    Differentiable ℂ fun z => (Sum.elim (α z) (β z) : I ⊕ I' → ℂ) := by
  refine differentiable_pi.2 fun i => ?_
  rcases i with i | i
  · exact differentiable_pi.1 ha i
  · exact differentiable_pi.1 hb i

end w249175.P.w478512
