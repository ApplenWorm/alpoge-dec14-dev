module
public import P.M87273

@[expose] public section

noncomputable section
namespace w439130.V.w121505.v126221
open MvPolynomial
open w439130.V.w214750.v126221 (subst)

namespace w103790

variable {σ υ : Type}

theorem w188592 (β : υ →₀ ℕ) : Function.Injective fun a : σ →₀ ℕ => a.sumElim β := by
  intro a a' h
  have := congrArg (fun s => (Finsupp.sumFinsuppEquivProdFinsupp s).1) h
  simpa [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] using this

theorem w392377 (a a' : σ →₀ ℕ) (b b' : υ →₀ ℕ) : a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  rw [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a, b), ← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a', b'),
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff, Prod.mk.injEq]

def v804236 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) : MvPolynomial σ ℤ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain (fun a : σ →₀ ℕ => a.sumElim β) H.coeff
    (w188592 β).injOn)

theorem w451441 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) (a : σ →₀ ℕ) :
    (v804236 β H).coeff a = H.coeff (a.sumElim β) := by
  rfl

theorem w273772 (β : υ →₀ ℕ) (H₁ H₂ : MvPolynomial (σ ⊕ υ) ℤ) : v804236 β (H₁ + H₂) = v804236 β H₁ + v804236 β H₂ := by
  ext a
  simp [w451441]

theorem w159007 [DecidableEq σ] [DecidableEq υ] (β b : υ →₀ ℕ) (a : σ →₀ ℕ) (c : ℤ) :
    v804236 β (monomial (a.sumElim b) c) = if b = β then monomial a c else 0 := by
  ext x
  rw [w451441, coeff_monomial]
  by_cases hb : b = β <;> by_cases ha : a = x <;> simp [hb, ha, coeff_monomial, w392377]

theorem v609126 (p : σ → ℚ) (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p H).coeff β = aeval p (v804236 β H) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial s c =>
    obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
    rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, w159007]
    have hX : (b.prod fun i k => (X i : MvPolynomial υ ℚ) ^ k) = monomial b 1 := by
      rw [monomial_eq, C_1, one_mul]
    have hC : (a.prod fun i k => (C (p i) : MvPolynomial υ ℚ) ^ k) = C (a.prod fun i k => p i ^ k) := by
      simp [map_finsuppProd]
    simp only [subst, aeval_monomial, Finsupp.prod_sumElim, Function.comp_def, Sum.elim_inl, Sum.elim_inr, hX, hC,
      C_mul_monomial, mul_one]
    rw [eq_intCast, ← map_intCast (C : ℚ →+* MvPolynomial υ ℚ), C_mul_monomial, coeff_monomial]
    by_cases hb : b = β <;> simp [hb, aeval_monomial]
  | add H₁ H₂ h₁ h₂ =>
    rw [subst, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← subst, ← subst, h₁, h₂, w273772, map_add]

theorem w257539 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (v804236 β H).totalDegree ≤ H.totalDegree := by
  refine Finset.sup_le fun a ha => ?_
  have hs : a.sumElim β ∈ H.support := by
    rw [mem_support_iff, ← w451441]; exact mem_support_iff.mp ha
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum_sumElim]
  exact Nat.le_add_right _ _

end w103790

open w103790 in
theorem w633251 : w103790 := by
  intro σ υ p H hH hsub
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hH
  obtain ⟨⟨a, β⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] at hs
  refine ⟨v804236 β H, ?_, w257539 β H, fun b => ⟨b.sumElim β, w451441 β H b⟩, ?_⟩
  · exact MvPolynomial.ne_zero_iff.mpr ⟨a, by rwa [w451441]⟩
  · rw [← v609126, hsub]
    rfl

end w439130.V.w121505.v126221
