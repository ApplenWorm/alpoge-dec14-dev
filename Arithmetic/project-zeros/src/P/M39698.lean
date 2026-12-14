module
public import P.M45825
public import P.M09036
public import P.M35108
public import P.M20150
public import P.M58109
public import P.M06469
public import P.M23469
public import P.M69902
public import P.M14136

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w601964

open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w539813 {ι κ : Type} [Fintype κ] [DecidableEq ι] (w683382 : κ → ι) (f : κ → w263970 L) (m : ℕ)
    (hf : ∀ k τ j, f k τ j ≤ m)
    (hd : ∀ k k', k ≠ k' → w683382 k = w683382 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (b : ι) (τ) (j) :
    w541013.w795044 w683382 f b τ j ≤ m := by
  unfold w541013.w795044
  by_cases h : ∃ k₀ ∈ Finset.univ.filter (fun k => w683382 k = b), f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, w713276⟩ := h
    rw [Finset.sum_eq_single_of_mem k₀ hk₀ (fun k hk w058584 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk₀
      exact hd k₀ k (Ne.symm w058584) (hk₀.trans hk.symm) τ j w713276)]
    exact hf k₀ τ j
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem v645221 (hH : v690086.w416668 L) : ∀ w568087 k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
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
          ∑ b, (E.A : ℝ) * w850857 m (Θ b) + s * E.w874025 κ q + E.g.β * (E.Z ^ k)⁻¹ := by
  intro w568087 k
  obtain ⟨c₁, h₁⟩ := w920300.w033922.v908000 hH w568087 (k + w568087 + 5)
  obtain ⟨w144888, hu⟩ := w575095 (L := L) (w568087 + 2) (k + 2)
  obtain ⟨km, cm, hm⟩ := w855982 (L := L) w568087 (k + 3)
  obtain ⟨cs, w800729⟩ := w920300.w601964.w419301.v022429 (L := L) w568087
  refine ⟨km, max (max c₁ w144888) (max cm cs), ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF r Θ s w408410 w528665 hS hS' hr hΘ hsA hβ f hf hd
  have w371426 := hE.mono (le_trans (le_max_left c₁ w144888) (le_max_left _ _))
  have w904687 := hE.mono (le_trans (le_max_right c₁ w144888) (le_max_left _ _))
  have w132949 := hE.mono (le_trans (le_max_left cm cs) (le_max_right _ _))
  have w845739 := hE.mono (le_trans (le_max_right cm cs) (le_max_right _ _))
  have w828914 := (w920300.w566687.v993887 E w683382 m q q' X w698149 w568087 hF).1
  obtain ⟨hm1, w677183, -, w788139, -, w132521, -, -, w847476, -, -, w528697⟩ := id hF
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have w814361 : 0 < E.g.β := E.g.w751549
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [w541013.A, Real.coe_toNNReal _ (mul_nonneg w814361.le w019127.le)]
  have w671926 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := w814361.le.trans hβ
  set s' : ℝ≥0 := (s / E.A).toNNReal with w849109
  have w559941 : s' ≤ 1 := by
    rw [w849109, Real.toNNReal_le_one]
    exact (div_le_one w671926).2 hsA
  have w178116 : (E.A : ℝ) * (s' : ℝ) = s := by
    rw [w849109, Real.coe_toNNReal _ (div_nonneg hs0 w671926.le)]
    field_simp
  have hmn : m ≤ E.sc.n := by exact_mod_cast w677183.trans E.w941426
  have w465220 := w539813 w683382 f m hf hd
  obtain ⟨w597482, w515559, hu0, w916552⟩ := w800729 E w845739 w683382 m q q' X w698149 hF Θ s' w408410 w559941 f w465220
  have hU : E.w797488 w683382 Θ s X w698149 = E.A • (E.w158919 Θ (fun _ => q') w698149 ⊞₂ s' • E.w837242 w683382 X w698149) := by
    have hc : E.A * s' = s.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, w178116, Real.coe_toNNReal _ hs0]
    rw [w541013.w797488, w541013.w158919, w903466.w658576, w883580.w024786, smul_smul, hc]
  rw [hU]
  set Y := w381257 Finset.univ (fun k₁ => E.ℛ.w293067 (E.v500975 (f k₁)) q (X k₁)) ⊞₂ E.w837242 w683382 X w698149 with w850221
  set Y' := E.w255346 w683382 f q' w698149 ⊞₂ E.w837242 w683382 X w698149 with w802602
  set u' := E.w158919 Θ (fun _ => q') w698149 ⊞₂ s' • E.w837242 w683382 X w698149 with w930210
  have hM : dist Y Y' ≤ (E.Z ^ (k + w568087 + 5))⁻¹ := h₁ E w371426 w683382 m q q' X w698149 hF f hf hd
  have hlip := E.S.v485645.w917559 Y Y' (w883580.Field.v690086.w528661.w247495 E.S.v485645 (E.A • u'))
  have w760735 : E.S.b Y (E.S.v885041 (E.A • u')) - E.S.b Y' (E.S.v885041 (E.A • u')) ≤
      2 * dist Y Y' * dist (E.S.v885041 (E.A • u')) v887503.o := (abs_le.mp hlip).2
  have w850081 : (E.A • u').v463997 = 0 := by
    rw [w560912.w064075, hu0, mul_zero]
  have hno : dist (E.S.v885041 (E.A • u')) v887503.o = E.A * w225675 u' := by
    have h := E.S.v485645.w128974 (E.A • u')
    rw [w738729 w850081, w903466.w889675] at h
    exact h
  have w974735 : E.S.b Y' (E.S.v885041 (E.A • u')) ≤ E.A * w530770 (E.S.v040221 Y') (E.S.v040221 u') + E.g.β * (E.Z ^ (k + 2))⁻¹ :=
    hu E w904687 Y' u' w597482 hu0 w515559
  have hΓ : Real.log (Fintype.card (κ → w778835 E.w.D q)) = E.w874025 κ q := by
    rw [w541013.w874025, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have w362475 : ∀ b, E.w323743 m (E.v500975 (w541013.w795044 w683382 f b)) q' := fun b =>
    w813709 (E := E) (w541013.w795044 w683382 f b) (w465220 b) hm1 hmn w677183 w847476
  have w040360 : ∀ b, E.w323743 m (Θ b) q' := fun b => ⟨hm1, hmn, w677183, w408410 b, w847476⟩
  have w836194 : Real.log (Fintype.card (κ → w778835 E.w.D q)) ≤ E.Z ^ w568087 := by rw [hΓ]; exact w132521
  have hmono : w530770 (E.S.v040221 Y') (E.S.v040221 u') ≤
      ∑ b, w850857 m (Θ b) + (s' : ℝ) * E.w874025 κ q + (E.Z ^ (k + 3))⁻¹ := by
    rw [← hΓ]
    exact hm E w132949 m r (fun b => E.v500975 (w541013.w795044 w683382 f b)) Θ (fun _ => q') w698149
      (fun o k => E.w377375 w683382 X w698149 k o) s' w788139 hr w836194 w559941 w362475 w040360 w528665 (fun _ => hS')
      (fun _ => w528697) w828914
  have w579332 : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg w019127.le _)
  have hZne : E.Z ≠ 0 := w019127.ne'
  have e1 : E.Z ^ (w568087 + 2) * E.Z * (E.Z ^ (k + w568087 + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + w568087 + 5 = (k + 2) + (w568087 + 2) + 1 by ring, pow_add, pow_add, pow_one]
    field_simp <;> ring
  have e2 : E.Z * (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + 3 = (k + 2) + 1 by ring, pow_succ]
    field_simp <;> ring
  have w694113 : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.w472339]
    rw [pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ w579332
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact hZ2
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have w247376 : dist (E.S.v885041 (E.A • u')) v887503.o ≤ E.A * E.Z ^ (w568087 + 2) := by
    rw [hno]
    exact mul_le_mul_of_nonneg_left w916552 w671926.le
  have w728137 : 2 * dist Y Y' * dist (E.S.v885041 (E.A • u')) v887503.o ≤ 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have h := mul_le_mul hM w247376 dist_nonneg (inv_nonneg.2 (pow_nonneg w019127.le _))
    have h' : (E.Z ^ (k + w568087 + 5))⁻¹ * (E.A * E.Z ^ (w568087 + 2)) = E.g.β * (E.Z ^ (k + 2))⁻¹ := by
      rw [hA, ← e1]
      ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans h'.le) (by norm_num)
  have w691567 : (E.A : ℝ) * w530770 (E.S.v040221 Y') (E.S.v040221 u') ≤
      ∑ b, (E.A : ℝ) * w850857 m (Θ b) + s * E.w874025 κ q + E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    calc (E.A : ℝ) * w530770 (E.S.v040221 Y') (E.S.v040221 u') ≤
          (E.A : ℝ) * (∑ b, w850857 m (Θ b) + (s' : ℝ) * E.w874025 κ q + (E.Z ^ (k + 3))⁻¹) :=
          mul_le_mul_of_nonneg_left hmono w671926.le
      _ = ∑ b, (E.A : ℝ) * w850857 m (Θ b) + ((E.A : ℝ) * (s' : ℝ)) * E.w874025 κ q +
          E.g.β * (E.Z * (E.Z ^ (k + 3))⁻¹) := by
          rw [mul_add, mul_add, Finset.mul_sum, hA]
          ring
      _ = _ := by rw [w178116, e2]
  have h4 : 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) = E.g.β * (4 * (E.Z ^ (k + 2))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left w694113 w814361.le
  linarith [w760735, w728137, w974735, w691567, h4]

end w920300.w601964

end
