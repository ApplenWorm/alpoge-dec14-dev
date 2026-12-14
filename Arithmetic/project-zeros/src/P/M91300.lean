module

public import P.M45825
public import P.M35108
public import P.M75395
public import P.M59908
public import P.M09036

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w541013

open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w595672 (hH : v690086.w416668 L) : ∀ w568087 k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ f : κ → w263970 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → w683382 k = w683382 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.w454603 (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => w683382 k₁ = b), f k₁ τ j) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.v886155 m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      w530770 (w381257 Finset.univ (fun k₁ => E.ℛ.w293067 (E.v500975 (f k₁)) q (X k₁)) ⊞₂ E.w837242 w683382 X w698149) (E.w343060 w683382 N X w698149) ≤
        E.w874025 κ q + (E.Z ^ k)⁻¹ := by
  intro w568087 k
  obtain ⟨c₁, h₁⟩ := w920300.w033922.v908000 hH w568087 (k + w568087 + 1)
  obtain ⟨c₂, h₂⟩ := w920300.w033922.split hH w568087 (k + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF f hf hd r N ht hr hS hq hN
  have hM := h₁ E (hE.mono (le_max_left _ _)) w683382 m q q' X w698149 hF f hf hd
  have hSp := h₂ E (hE.mono (le_max_right _ _)) w683382 m q q' X w698149 hF f hf hd r N ht hr hS hq hN
  have hn := w920300.w033922.w474775 E w683382 m q q' X w698149 w568087 hF r N hq
  have hz : (0 : ℝ) < E.Z := by linarith [E.w472339]
  have hz3 : (3 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have hlip := w366186 (E.w343060 w683382 N X w698149)
    (w381257 Finset.univ (fun k₁ => E.ℛ.w293067 (E.v500975 (f k₁)) q (X k₁)) ⊞₂ E.w837242 w683382 X w698149)
    (E.w255346 w683382 f q' w698149 ⊞₂ E.w837242 w683382 X w698149)
  rw [w044525 (E.w343060 w683382 N X w698149), w044525 (E.w343060 w683382 N X w698149)] at hlip
  have hpk : (0 : ℝ) < E.Z ^ w568087 := pow_pos hz _
  have e1 : E.Z ^ w568087 * (E.Z ^ (k + w568087 + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + w568087 + 1 = (k + 1) + w568087 by ring, pow_add]
    field_simp
  have e2 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h3 : 3 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hz]; exact hz3
    rw [pow_succ, mul_inv]
    have hk : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hz.le _)
    nlinarith
  have w728137 : w225675 (E.w343060 w683382 N X w698149) *
      dist (w381257 Finset.univ (fun k₁ => E.ℛ.w293067 (E.v500975 (f k₁)) q (X k₁)) ⊞₂ E.w837242 w683382 X w698149)
        (E.w255346 w683382 f q' w698149 ⊞₂ E.w837242 w683382 X w698149) ≤ 2 * (E.Z ^ (k + 1))⁻¹ := by
    calc _ ≤ (2 * E.Z ^ w568087) * (E.Z ^ (k + w568087 + 1))⁻¹ :=
          mul_le_mul hn hM dist_nonneg (by positivity)
      _ = 2 * (E.Z ^ (k + 1))⁻¹ := by rw [mul_assoc, e1]
  have := (abs_le.1 hlip).2
  linarith

end w920300.w541013

end
