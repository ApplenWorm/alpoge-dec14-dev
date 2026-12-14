module

public import P.M45825
public import P.M09036
public import P.M58109
public import P.M62826
public import P.M45251
public import P.M34679
public import P.M14136

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w541013

open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w062706 (hH : v690086.w416668 L) : ∀ w568087 k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ (r : ℕ) (Θ : ι → w354910 L) (s : ℝ), (∀ b, w354910.w662836 E.g m (Θ b)) → (∀ b, E.w328791 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.v886155 m r q → E.v886155 m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ (a : w354910 L) (k₁ : κ), E.w323743 m a q →
      E.S.b (E.ℛ.w293067 a q (X k₁)) (E.S.v885041 (E.A • E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁))) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.w293067 a q (X k₁)) (E.S.v885041 (E.w797488 w683382 Θ s X w698149)) := by
  intro w568087 k
  obtain ⟨w595371, cr, hr⟩ := w118307 (L := L) (w568087 + 2) (k + 1)
  obtain ⟨w244205, co, ho⟩ := w920300.w566687.w597828.w775305 hH w568087 (w595371 + k + 3)
  obtain ⟨cs, hs⟩ := w920300.w566687.w597828.v022429 (L := L) w568087
  obtain ⟨cm, hm⟩ := w920300.w566687.move (L := L) w568087
  refine ⟨w244205, max (max cr co) (max cs cm) + w568087 + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF r Θ s w408410 w528665 w641307 w909742 w347094 w497236 hsA w761064 a k₁ w604799
  have hM1 : cr ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : co ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : cs ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_right _ _)
  have w627551 : cm ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hy0, w286368, hu0, w916552, hw0, hwn⟩ :=
    hs E (hE.mono (by omega)) w683382 m q q' X w698149 hF Θ s w408410 hsA a k₁ w604799
  obtain ⟨w797454, w975256⟩ :=
    ho E (hE.mono (by omega)) w683382 m q q' X w698149 hF r Θ s w408410 w528665 w641307 w909742 w347094 hsA w761064 a k₁ w604799
  have w495259 := hm E (hE.mono (by omega)) w683382 m q q' X w698149 hF Θ s w408410 w497236 hsA w761064 k₁
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have hZne : E.Z ≠ 0 := w019127.ne'
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos w857782
  have w814361 : 0 ≤ E.g.β := le_trans (pow_nonneg w404670.le _) E.w654594.1.2.2.2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [w541013.A, Real.coe_toNNReal _ (mul_nonneg w814361 w019127.le)]
  have w650394 : w530770 (E.S.v040221 (E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁)))
        (E.S.v040221 (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
          (s / E.A).toNNReal • E.w837242 w683382 X w698149)) -
      w530770 (E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁))
        (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
          (s / E.A).toNNReal • E.w837242 w683382 X w698149) ≤ (E.Z ^ w595371)⁻¹ :=
    w797454.trans (inv_anti₀ (pow_pos w019127 _) (pow_le_pow_right₀ w081952 (by omega)))
  have w815496 := hr E (hE.mono (by omega)) _ _ _ hy0 hu0 hw0 w286368 w916552 hwn w650394
  have hlip := E.S.v485645.w388680 (E.ℛ.w293067 a q (X k₁))
    (w883580.Field.v690086.w528661.w247495 E.S.v485645 (E.w797488 w683382 Θ s X w698149))
    (w883580.Field.v690086.w528661.w247495 E.S.v485645 (E.A • (E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁) ⊞₂
          (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
            (s / E.A).toNNReal • E.w837242 w683382 X w698149))))
  have hdist := (w883580.Field.v690086.w528661.w995829 E.S.v485645 _ _).trans w495259
  have hL := mul_le_mul (mul_le_mul_of_nonneg_left w286368 (by norm_num : (0 : ℝ) ≤ 2)) hdist dist_nonneg
    (by positivity)
  have w079149 := mul_le_mul_of_nonneg_left w975256 E.A.coe_nonneg
  rw [mul_neg] at w079149
  have w222497 : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) E.w472339
  have w579332 : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg w019127.le _)
  have w400209 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    rw [pow_succ, mul_inv]
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (100 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w222497 w579332) w814361
      _ = E.g.β * (E.Z ^ k)⁻¹ / 100 := by ring
  have w746773 : E.Z * (E.Z ^ (k + 1 + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [pow_succ E.Z (k + 1), mul_inv, mul_left_comm, mul_inv_cancel₀ hZne, mul_one]
  have w238992 : (E.A : ℝ) * (E.Z ^ (w595371 + k + 3))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    calc (E.A : ℝ) * (E.Z ^ (w595371 + k + 3))⁻¹ ≤ (E.A : ℝ) * (E.Z ^ (k + 1 + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos w019127 _) (pow_le_pow_right₀ w081952 (by omega)))
            E.A.coe_nonneg
      _ = E.g.β * (E.Z * (E.Z ^ (k + 1 + 1))⁻¹) := by rw [hA]; ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [w746773]
      _ ≤ _ := w400209
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.w126749.le (sq_nonneg _)
  have hZT : E.Z ^ (w568087 + 2) * E.Z * E.Z ^ k ≤ E.sc.T := by
    calc E.Z ^ (w568087 + 2) * E.Z * E.Z ^ k = E.Z ^ (w568087 + k + 3) := by ring
      _ ≤ E.Z ^ (max (max cr co) (max cs cm) + w568087 + k + 10) := pow_le_pow_right₀ w081952 (by omega)
      _ ≤ E.sc.T := hE.2.1
  have w957931 : (E.sc.T ^ E.w229224)⁻¹ ≤ (E.sc.T ^ 10)⁻¹ :=
    inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 (by have := hE.1; omega))
  have w805876 : E.sc.T ^ 3 * (E.sc.T ^ 10)⁻¹ = (E.sc.T ^ 7)⁻¹ := by
    rw [show E.sc.T ^ 10 = E.sc.T ^ 3 * E.sc.T ^ 7 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ w404670.ne'), one_mul]
  have w251178 : E.sc.T ^ 3 * E.sc.e ≤ (E.sc.T ^ 7)⁻¹ := by
    rw [← w805876]
    exact mul_le_mul_of_nonneg_left (E.w654594.1.1.1.trans w957931) (pow_nonneg w404670.le _)
  have h7 : (E.sc.T ^ 7)⁻¹ ≤ (100 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (le_trans E.sc.w487912 (le_self_pow₀ w857782 (by norm_num)))
  have w911673 : 6 * E.Z ^ (w568087 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k ≤ (2 : ℝ)⁻¹ := by
    calc 6 * E.Z ^ (w568087 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k =
          6 * (E.Z ^ (w568087 + 2) * E.Z * E.Z ^ k) * (E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ 6 * E.sc.T * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZT (by norm_num)) he0
      _ = 6 * (E.sc.T ^ 3 * E.sc.e) := by ring
      _ ≤ 6 * (100 : ℝ)⁻¹ := by linarith
      _ ≤ (2 : ℝ)⁻¹ := by norm_num
  have hX : 6 * E.Z ^ (w568087 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := by
    calc 6 * E.Z ^ (w568087 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) =
          6 * E.Z ^ (w568087 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k * (E.Z ^ k)⁻¹ :=
          (mul_inv_cancel_right₀ (pow_ne_zero _ hZne) _).symm
      _ ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right w911673 w579332
  have w303042 : 2 * E.Z ^ (w568087 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    calc 2 * E.Z ^ (w568087 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) =
          E.g.β * (6 * E.Z ^ (w568087 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2)) := by rw [hA]; ring
      _ ≤ E.g.β * ((2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹) := mul_le_mul_of_nonneg_left hX w814361
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have w760735 : E.S.b (E.ℛ.w293067 a q (X k₁)) (E.S.v885041 (E.A • (E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁) ⊞₂
          (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
            (s / E.A).toNNReal • E.w837242 w683382 X w698149)))) -
      2 * E.Z ^ (w568087 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      E.S.b (E.ℛ.w293067 a q (X k₁)) (E.S.v885041 (E.w797488 w683382 Θ s X w698149)) := by
    have h1 := (abs_le.mp hlip).1
    have h2 := hL
    linarith
  have w791888 : E.S.b (E.ℛ.w293067 a q (X k₁)) (E.S.v885041 (E.A • E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁))) -
      (E.A : ℝ) * (E.Z ^ (w595371 + k + 3))⁻¹ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
      E.S.b (E.ℛ.w293067 a q (X k₁)) (E.S.v885041 (E.A • (E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁) ⊞₂
          (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
            (s / E.A).toNNReal • E.w837242 w683382 X w698149)))) := by
    linarith
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg w814361 w579332
  linarith

end w920300.w541013

end
