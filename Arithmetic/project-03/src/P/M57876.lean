module
public import P.M74252

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private theorem w872001 (d e : ℕ)
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ)
    (n : (w935068 g M ⊕ w935068 g M) →₀ ℕ) :
    (w508611 d e P).coeff n =
      if w862460 n = d ∧ w698547 n = e then P.coeff n else 0 := by
  classical
  unfold w508611
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : P.coeff n = 0
  · simp [h]
  · simp [Finset.mem_filter, mem_support_iff, h]

private theorem w726817 (d e : ℕ)
    (P Q : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    w508611 d e (P + Q) = w508611 d e P + w508611 d e Q := by
  ext n
  by_cases hc : w862460 n = d ∧ w698547 n = e <;>
    simp [w872001, hc]

private theorem w142819 (d e : ℕ)
    (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) (a : ℂ) :
    w508611 d e (monomial m a) =
      if w862460 m = d ∧ w698547 m = e then monomial m a else 0 := by
  ext n
  rw [w872001, coeff_monomial]
  by_cases hmn : m = n
  · subst hmn
    by_cases hc : w862460 m = d ∧ w698547 m = e <;> simp [hc]
  · by_cases hc : w862460 m = d ∧ w698547 m = e <;> simp [hc, coeff_monomial, hmn]

private theorem w537890 (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) (a : ℂ) :
    w256730 σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * m.prod fun x k => Sum.elim ε ε x ^ k) := by
  have key : ∀ x : w935068 g M ⊕ w935068 g M,
      Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
        (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
          MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) := by
    rintro (c | c) <;> rfl
  rw [w256730, aeval_monomial, monomial_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [key, mul_pow, Finsupp.prod_mul, algebraMap_eq, C_mul, map_finsuppProd, map_pow]
  ring

private theorem w877415 (σ : w935068 g M ≃ w935068 g M)
    (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) :
    w862460 (m.mapDomain (Sum.map σ σ)) = w862460 m := by
  unfold w862460
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inl c)

private theorem w097708 (σ : w935068 g M ≃ w935068 g M)
    (m : (w935068 g M ⊕ w935068 g M) →₀ ℕ) :
    w698547 (m.mapDomain (Sum.map σ σ)) = w698547 m := by
  unfold w698547
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inr c)

theorem w522252 (g M : ℕ) : w710161 g M := by
  intro φ σ ε P d e
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [map_monomial, w537890, w142819, w142819,
      w877415, w097708]
    split_ifs
    · rw [map_monomial, w537890]
    · simp
  | add p q hp hq =>
    simp only [map_add, w726817, hp, hq]

end w439130.w611278
