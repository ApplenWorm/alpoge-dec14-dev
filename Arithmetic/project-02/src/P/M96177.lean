import P.M76024

noncomputable section

namespace w439130.w902588

variable (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def w960936 : Subfield F where
  carrier := {f | ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → j f = f}
  mul_mem' ha hb j σ h := by rw [map_mul, ha j σ h, hb j σ h]
  add_mem' ha hb j σ h := by rw [map_add, ha j σ h, hb j σ h]
  one_mem' j _ _ := map_one j
  zero_mem' j _ _ := map_zero j
  neg_mem' ha j σ h := by rw [map_neg, ha j σ h]
  inv_mem' a ha j σ h := by rw [map_inv₀, ha j σ h]

def w073616 (g n : ℕ) (K : Type) [Field K] [Algebra ℂ K] : Prop :=
  ∃ (i : w265185 Ω F →ₐ[ℂ] K) (p : Fin n → w960936 Ω F →+* K),
    (∀ l (μ : w265185 Ω F) (f : w960936 Ω F), f.1 = algebraMap Ω F μ.1 → p l f = i μ) ∧
    IntermediateField.adjoin ℂ (Set.range i ∪ ⋃ l, Set.range (p l)) = ⊤ ∧ Algebra.trdeg ℂ K = (3 * g - 3 + n : ℕ)

def w277112 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], w597018 Ω F g →
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ μ ∈ w265185 Ω F, σ μ = μ) ↔
    ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) ∧
  (∀ j : F ≃ₐ[Ω] F, j = 1) ∧ (∀ c, algebraMap Ω F c ∈ w960936 Ω F ↔ c ∈ w265185 Ω F) ∧
  IntermediateField.adjoin Ω (w960936 Ω F : Set F) = ⊤ ∧
  ∀ n, ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), w073616 Ω F g n K

end w439130.w902588
