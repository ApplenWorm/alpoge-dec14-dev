module
public import P.M71087

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField IsDedekindDomain w351061

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def w023397 (l : HeightOneSpectrum (𝓞 F)) {α : Type} [Fintype α] (u : α → K) : Submodule (𝓞 F) K where
  carrier := {h | ∃ c : α → F, (∀ a, l.valuation F (c a) ≤ 1) ∧ h = ∑ a, c a • u a}
  zero_mem' := ⟨0, fun a => by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', fun a => Valuation.map_add_le _ (hc a) (hc' a), by simp [add_smul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro r _ ⟨c, hc, rfl⟩
    refine ⟨fun a => (r : F) * c a, fun a => ?_, ?_⟩
    · rw [map_mul]
      exact mul_le_one' (l.valuation_le_one r) (hc a)
    · rw [← algebraMap_smul F r, Finset.smul_sum]
      simp only [mul_smul]

variable (F) in
def w839453 (m : ℕ) {α : Type} (e : α → K) (B : ℝ) : Prop :=
  ∃ (M : ℕ) (b : Fin M → K), LinearIndependent F b ∧
    ∀ τ : Fin m → α, ∃ T : Fin M → F, (∀ j, ht (T j) ≤ B) ∧ ∏ i, e (τ i) = ∑ j, T j • b j

structure w707386 {n : ℕ} (E : Submodule F K) (Λ : Submodule (𝓞 F) K) (N : InfinitePlace F → K → ℝ) (Q : ℝ)
    (f : Fin n → K) (lam : Fin n → ℝ) : Prop where
  linearIndependent : LinearIndependent F f
  span_eq : Submodule.span F (Set.range f) = E
  mem : ∀ a, f a ∈ Λ
  index : ∃ N₀ : ℕ, 0 < N₀ ∧ (N₀ : ℝ) ≤ Q ∧ ∀ s ∈ Λ, ∃ c : Fin n → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a
  norm_le : ∀ v a, N v (f a) ≤ lam a
  w885205 : ∀ (v : InfinitePlace F) (c : Fin n → F) a, v (c a) * lam a ≤ Q * N v (∑ i, c i • f i)

end w439130.w250134
