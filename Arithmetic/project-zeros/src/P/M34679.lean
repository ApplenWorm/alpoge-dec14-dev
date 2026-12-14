module

public import P.M45825
public import P.M09036
public import P.M91244
public import P.M75862

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w566687.w597828

open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w775305 (hH : v690086.w416668 L) : ∀ w568087 k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ (r : ℕ) (Θ : ι → w354910 L) (s : ℝ), (∀ b, w354910.w662836 E.g m (Θ b)) → (∀ b, E.w328791 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.v886155 m r q → E.v886155 m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : w354910 L) (k₁ : κ), E.w323743 m a q →
      w530770 (E.S.v040221 (E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁))) (E.S.v040221 (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
               (s / E.A).toNNReal • E.w837242 w683382 X w698149)) -
               w530770 (E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁)) (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
               (s / E.A).toNNReal • E.w837242 w683382 X w698149) ≤ (E.Z ^ k)⁻¹ ∧
      -(E.Z ^ k)⁻¹ ≤ w530770 (E.ℛ.w293067 a q (X k₁)) (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
          (s / E.A).toNNReal • E.w837242 w683382 X w698149) := by
  intro w568087 k
  obtain ⟨k', cr, hr⟩ := w543356.w175402 (L := L) w568087 (k + 1)
  obtain ⟨cl, hl⟩ := w543356.w996297 (L := L) w568087
  refine ⟨k', max cr cl + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF r Θ s w408410 w528665 w641307 w909742 w347094 hsA w761064 a k₁ w604799
  have w652731 : cr ≤ max cr cl + k + 10 := by omega
  have w005232 : cl ≤ max cr cl + k + 10 := by omega
  have w287464 : E.w323743 m (Θ (w683382 k₁)) q := ⟨w604799.1, w604799.2.1, w604799.2.2.1, w408410 _, w604799.2.2.2.2⟩
  have h1 := hr E (hE.mono w652731) w683382 m q q' X w698149 hF r Θ s w408410 w528665 w641307 w909742 w347094 hsA w761064 k₁
  have h2 := hl E (hE.mono w005232) w683382 m q q' X w698149 hF Θ s w408410 hsA w761064 (Θ (w683382 k₁)) k₁ w287464
  have h3 := hl E (hE.mono w005232) w683382 m q q' X w698149 hF Θ s w408410 hsA w761064 a k₁ w604799
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos w857782
  have w828013 : (E.sc.T ^ E.w229224)⁻¹ ≤ (E.sc.T ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 (by have := hE.1; omega))
  have he : E.sc.e * E.sc.T ^ 2 ≤ E.sc.T⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (E.w654594.1.1.1.trans w828013) (sq_nonneg _)
      _ = E.sc.T⁻¹ := by
          rw [show E.sc.T ^ 3 = E.sc.T ^ 2 * E.sc.T by ring, mul_inv, mul_comm, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ w404670.ne'), one_mul]
  have w658307 : E.sc.T⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos w019127 _) ((pow_le_pow_right₀ w081952 (by omega : k + 1 ≤ max cr cl + k + 10)).trans hE.2.1)
  have w579332 : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg w019127.le _)
  have w762892 : 0 ≤ (E.Z ^ (k + 1))⁻¹ := inv_nonneg.2 (pow_nonneg w019127.le _)
  have hsum : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have w222497 : E.Z⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_trans (by norm_num) E.w472339)
    have h := mul_le_mul_of_nonneg_left w222497 w579332
    rw [pow_succ, mul_inv]
    linarith
  constructor
  · linarith
  · linarith

end w920300.w566687.w597828

end
