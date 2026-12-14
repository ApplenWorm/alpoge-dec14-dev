module

public import P.M45825
public import P.M09036
public import P.M91504
public import P.M39698
public import P.M35837

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w541013

open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w463175 (hH : v690086.w416668 L) : ∀ w568087 k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ (r : ℕ) (Θ : ι → w354910 L) (s : ℝ), (∀ b, w354910.w662836 E.g m (Θ b)) → (∀ b, E.w328791 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.v886155 m r q → E.v886155 m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → w263970 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → w683382 k = w683382 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      E.S.b (w381257 Finset.univ (fun k₁ => E.ℛ.w293067 (E.v500975 (f k₁)) q (X k₁)) ⊞₂ E.w837242 w683382 X w698149)
            (E.S.v885041 (E.w797488 w683382 Θ s X w698149)) ≤
          ∑ b, (E.A : ℝ) * w850857 m (Θ b) + s * E.w874025 κ q + E.g.β * (E.Z ^ k)⁻¹ ∧
        s * E.w874025 κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.w837242 w683382 X w698149) (E.S.v885041 (E.w797488 w683382 Θ s X w698149)) := by
  intro w568087 k
  obtain ⟨k₁, c₁, h₁⟩ := w920300.w601964.v645221 hH w568087 k
  obtain ⟨k₂, c₂, h₂⟩ := w920300.w601964.v388482 hH w568087 k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF r Θ s w408410 w528665 hS hS' hr hΘ hsA hβ f hf hd
  have hz : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w833932 : ∀ i, i ≤ max k₁ k₂ → ∀ b, E.w328791 m r (E.Z ^ i)⁻¹ (Θ b) := fun i hi b =>
    w541013.w328791.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hz) _) (pow_le_pow_right₀ hz hi)) (w528665 b)
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) w683382 m q q' X w698149 hF r Θ s w408410 (w833932 k₁ (le_max_left _ _)) hS hS' hr hΘ
      hsA hβ f hf hd,
    h₂ E (hE.mono (le_max_right _ _)) w683382 m q q' X w698149 hF r Θ s w408410 (w833932 k₂ (le_max_right _ _)) hS hS' hr hΘ
      hsA hβ f hf hd⟩

end w920300.w541013

end
