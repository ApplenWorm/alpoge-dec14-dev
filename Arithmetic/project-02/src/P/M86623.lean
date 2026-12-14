module
public import P.M40309
public import P.M53349

@[expose] public section

noncomputable section
namespace w387988.w430892.w064250
open MvPolynomial
variable {r : ℕ} {ι' : Type} {F : Type} [Field F] [DecidableEq F]

abbrev v115311 (σ : ι' → MvPolynomial (Fin (r + 1)) F) : Type :=
  (i : ι') × ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)

def w550701 (σ : ι' → MvPolynomial (Fin (r + 1)) F) (s : v115311 σ) : F := (σ s.1).coeff s.2

def w429289 (σ : ι' → MvPolynomial (Fin (r + 1)) F) (i : ι') (α : Fin (r + 1) →₀ ℕ) : Option (v115311 σ × Fin 4) :=
  if h : α ∈ (σ i).support ∧ (σ i).coeff α ≠ 1 then some (⟨i, α, Finset.mem_filter.2 h⟩, 0) else none

variable [Fintype ι'] [DecidableEq ι']

def v220501 (k : Type) [Field k] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (p : Fin (r + 1) × ι') :
    MvPolynomial (Fin (dim (v115311 σ) r + 1)) k :=
  ∑ α ∈ (σ p.2).support, Y (p.1, w429289 σ p.2 α) * ∏ m, Y (m, none) ^ α m

variable {k : Type} [Field k]

theorem w352621 {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hσ : v178736 σ) :
    v178736 (v220501 k σ) := by
  rintro ⟨l, i⟩
  obtain ⟨e, he⟩ := hσ i
  refine ⟨1 + e, ?_⟩
  simp only [v220501, Y]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have w795580 : ∑ m, α m = e := by
    have := he (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have := (isHomogeneous_X k (v382616 _ r (l, w429289 σ i α))).mul
    (IsHomogeneous.prod Finset.univ (fun m => (X (v382616 _ r (m, none)) : MvPolynomial _ k) ^ α m)
      (fun m => 1 * α m) fun m _ => (isHomogeneous_X _ _).pow _)
  simpa [w795580] using this

theorem w841293 [Algebra k F] (σ : ι' → MvPolynomial (Fin (r + 1)) F) (z : Fin (r + 1) → F)
    (p : Fin (r + 1) × ι') : aeval (w335257 z (w550701 σ)) (v220501 k σ p) = z p.1 * aeval z (σ p.2) := by
  have w573381 : ∀ α ∈ (σ p.2).support, v821038 (w550701 σ) (w429289 σ p.2 α) = (σ p.2).coeff α := by
    intro α hα
    by_cases h1 : (σ p.2).coeff α = 1
    · simp [w429289, h1, v821038]
    · simp [w429289, hα, h1, v821038, w550701]
  have hnone : v821038 (w550701 σ) (none : w408743 (v115311 σ)) = 1 := rfl
  simp only [v220501, Y, map_sum, map_mul, map_prod, map_pow, aeval_X]
  simp only [w335257, Equiv.symm_apply_apply, hnone, mul_one]
  conv_rhs => rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [w573381 α hα]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem w086610 {K : Type} [Field K] [Algebra k K] [Algebra F K] (σ : ι' → MvPolynomial (Fin (r + 1)) F)
    (x : Fin (dim (v115311 σ) r + 1) → K) (o : Fin (r + 1)) (ho : x (v382616 _ r (o, none)) = 1)
    (hc : ∀ s, x (v382616 _ r (o, some (s, 0))) = algebraMap F K (w550701 σ s))
    (hx : ∀ i, aeval x (v220501 k σ (o, i)) = 0) (i : ι') :
    aeval (fun l => x (v382616 _ r (l, none))) (σ i) = 0 := by
  have w573381 : ∀ α ∈ (σ i).support, x (v382616 _ r (o, w429289 σ i α)) = algebraMap F K ((σ i).coeff α) := by
    intro α hα
    by_cases h1 : (σ i).coeff α = 1
    · simp [w429289, h1, ho]
    · simp [w429289, hα, h1, hc, w550701]
  have h := hx i
  simp only [v220501, Y, map_sum, map_mul, map_prod, map_pow, aeval_X] at h
  rw [← h, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  exact Finset.sum_congr rfl fun α hα => by rw [w573381 α hα]

end w387988.w430892.w064250
