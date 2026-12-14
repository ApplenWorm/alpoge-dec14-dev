module
public import P.M40740

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
namespace w304950
open MvPolynomial

def v907828 (α β γ δ : ℚ) : w260135 →ₐ[ℚ] w260135 :=
  aeval ![C α * X 0 + C β * X 1, C γ * X 0 + C δ * X 1]

theorem w226009 (α β γ δ α' β' γ' δ' : ℚ) (h₁ : α * α' + β * γ' = 1) (h₂ : α * β' + β * δ' = 0)
    (h₃ : γ * α' + δ * γ' = 0) (h₄ : γ * β' + δ * δ' = 1) :
    (v907828 α' β' γ' δ').comp (v907828 α β γ δ) = AlgHom.id ℚ w260135 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [v907828, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, aeval_C,
      algebraMap_eq, aeval_X, Matrix.cons_val_one]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₁ + x 1 * h₂
  · simp only [v907828, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_mul,
      aeval_C, algebraMap_eq, aeval_X]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₃ + x 1 * h₄

def w790698 (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) : w260135 ≃ₐ[ℚ] w260135 :=
  AlgEquiv.ofAlgHom (v907828 α β γ δ)
    (v907828 (δ / (α * δ - β * γ)) (-β / (α * δ - β * γ)) (-γ / (α * δ - β * γ))
      (α / (α * δ - β * γ)))
    (w226009 _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))
    (w226009 _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))

theorem w080714 (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) (p : w260135) :
    w790698 α β γ δ h p = v907828 α β γ δ p := rfl

theorem w687523 (p₁ p₂ p₃ p₄ p₅ : ℚ) :
    degreeOf 0 (C p₁ * (X 0 * X 1) + C p₂ * X 1 ^ 2 + C p₃ * X 0 + C p₄ * X 1 + C p₅ : w260135) ≤ 1 := by
  have w966046 : degreeOf 0 (X 0 : w260135) ≤ 1 := by simp
  have hX1 : degreeOf 0 (X 1 : w260135) = 0 := degreeOf_X_of_ne (by decide)
  have w562491 : degreeOf 0 (X 1 ^ 2 : w260135) = 0 := degreeOf_X_pow_of_ne 2 (by decide)
  have hC : ∀ a : ℚ, degreeOf 0 (C a : w260135) = 0 := fun a => degreeOf_C a 0
  have hmul : ∀ p q : w260135, degreeOf 0 (p * q) ≤ degreeOf 0 p + degreeOf 0 q := degreeOf_mul_le 0
  have w081924 : ∀ p q : w260135, degreeOf 0 (p + q) ≤ max (degreeOf 0 p) (degreeOf 0 q) :=
    degreeOf_add_le 0
  have h₁ : degreeOf 0 (C p₁ * (X 0 * X 1) : w260135) ≤ 1 :=
    (hmul _ _).trans (by have := hmul (X 0) (X 1); rw [hC]; omega)
  have h₂ : degreeOf 0 (C p₂ * X 1 ^ 2 : w260135) ≤ 1 := (hmul _ _).trans (by rw [hC, w562491]; omega)
  have h₃ : degreeOf 0 (C p₃ * X 0 : w260135) ≤ 1 := (hmul _ _).trans (by rw [hC]; omega)
  have h₄ : degreeOf 0 (C p₄ * X 1 : w260135) ≤ 1 := (hmul _ _).trans (by rw [hC, hX1]; omega)
  refine (w081924 _ _).trans (max_le ((w081924 _ _).trans (max_le ((w081924 _ _).trans (max_le
    ((w081924 _ _).trans (max_le h₁ h₂)) h₃)) h₄)) (by rw [hC]; omega))

theorem w653907 (A B C' D E G α β γ δ : ℚ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    v907828 α β γ δ (w098123 A B C' D E G) =
      C (2 * A * α * β + B * (α * δ + β * γ) + 2 * C' * γ * δ) * (X 0 * X 1) +
        C (A * β ^ 2 + B * β * δ + C' * δ ^ 2) * X 1 ^ 2 + C (D * α + E * γ) * X 0 +
        C (D * β + E * δ) * X 1 + C G := by
  simp only [w098123, v907828, map_add, map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine MvPolynomial.funext fun x => ?_
  simp only [map_add, map_mul, map_pow, eval_C, eval_X]
  linear_combination x 0 ^ 2 * hz

theorem w226039 (A B C' D E G α β γ δ : ℚ) (w557112 : α * δ - β * γ ≠ 0) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    w850933 (w098123 A B C' D E G) w483981 := by
  refine ⟨w790698 α β γ δ w557112, 0, ?_, ?_, ?_⟩
  · simp [w284285, ev, w080714, v907828]
  · rw [w080714, w653907 A B C' D E G α β γ δ hz]
    exact w687523 _ _ _ _ _
  · intro c hc
    refine ⟨0, fun t ht => ?_⟩
    simp only [w284285, ev, w080714, v907828, aeval_X, w483981, Set.mem_ofPred_eq]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_add,
      map_mul, eval_C, eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> positivity

end w304950
end w439130.v648205.w626428
