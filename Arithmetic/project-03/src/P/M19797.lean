module
public import P.M23174

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w571622

open MvPolynomial

variable {g s : ℕ} {κ : Type} (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ) (c : Fin s → κ)

theorem w826820 (μ : Fin s × Fin g →₀ ℕ) (a : ℂ) :
    w570182 h c (monomial μ a) = a * ∏ b, h (c b) (monomial (w107857 μ b) 1) := by
  have e : monomial μ a = a • (basisMonomials (Fin s × Fin g) ℂ μ) := by
    simp only [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [e, w570182, map_smul, Module.Basis.constr_basis, smul_eq_mul]

theorem w275234 (ν : Fin s → Fin g →₀ ℕ) (b : Fin s) :
    w107857 (∑ b', Finsupp.mapDomain (fun j => (b', j)) (ν b')) b = ν b := by
  classical
  ext j
  simp only [w107857, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_finset_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single b]
  · exact Finsupp.mapDomain_apply_of_injective (fun j₁ j₂ hj => (Prod.mk.inj hj).2) _ _
  · intro b' _ hb'
    exact Finsupp.mapDomain_notin_range _ _ (by
      rintro ⟨j', hj'⟩
      exact hb' (Prod.mk.inj hj').1)
  · simp

theorem w929734 (P : Fin s → MvPolynomial (Fin g) ℂ) :
    w570182 h c (∏ b, rename (fun j => (b, j)) (P b)) = ∏ b, h (c b) (P b) := by
  classical
  have hP : ∀ b, P b = ∑ ν : (P b).support, C ((P b).coeff ν) * monomial ν.val 1 := fun b => by
    conv_lhs => rw [(P b).as_sum]
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun ν _ => by rw [C_mul_monomial, mul_one]
  have lhs : ∏ b, rename (fun j => (b, j)) (P b) = ∑ f : (b : Fin s) → (P b).support,
      C (∏ b, (P b).coeff (f b)) * monomial (∑ b, Finsupp.mapDomain (fun j => (b, j)) (f b).val) 1 := by
    conv_lhs => enter [2, b]; rw [hP b]
    simp only [map_sum, map_mul, rename_C, rename_monomial]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, ← monomial_sum_one]
  have rhs : ∏ b, h (c b) (P b) = ∑ f : (b : Fin s) → (P b).support,
      ∏ b, ((P b).coeff (f b) * h (c b) (monomial (f b).val 1)) := by
    conv_lhs => enter [2, b]; rw [hP b]
    simp only [map_sum, C_mul', map_smul, smul_eq_mul]
    rw [Fintype.prod_sum]
  rw [lhs, rhs, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [C_mul_monomial, mul_one, w826820, Finset.prod_mul_distrib]
  simp only [w275234]

theorem w645711 : w650849 := by
  intro g s D κ h c k ℓ
  have e : ∏ t, rename (fun j => (k t, j)) (ℓ t) = ∏ b, rename (fun j => (b, j)) (∏ t with k t = b, ℓ t) := by
    rw [← Finset.prod_fiberwise Finset.univ k (fun t => rename (fun j => (k t, j)) (ℓ t))]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
  rw [e, w929734]

end w439130.w611278.w960669.w571622
