module

public import P.M43692
public import P.M42036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w777362
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open w528179

theorem w629638 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : w131897 → w778835 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → w668408 E.w E.sc m q → w369767 X →
      w225675 (E.A • E.ℛ.w293067 (E.w740982 (E.w409180 (fun _ => σ) r)) q X) ^ 2 ≤
        E.w348346 * (E.v908082.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 5, ?_⟩
  intro E hE m r q _ σ X hm hrm w677183 hmn hσ w492202 hr hq hX
  have w732630 : ∀ j, 0 ≤ σ j := fun j => by
    linarith [hσ (le_max_left j r), hr (max j r) (le_max_right j r)]
  have hon : w354910.w662836 E.g m (E.w740982 (E.w409180 (fun _ => σ) r)) :=
    w958108 E (fun τ j k => w282824 E r (fun _ _ k => w492202 k) τ j k)
      (fun τ j k => w221432 E r (fun _ _ => hσ) τ j k)
      (fun τ j k hk => w153292 E _ (le_trans hrm hk) τ j)
  have w630299 : w733139 E.w E.sc E.w229224 E.B m (E.w740982 (E.w409180 (fun _ => σ) r)) :=
    ⟨hm, hmn, E.g, E.w654594, E.w989337, hon⟩
  have hcR : k + 5 ≤ E.w229224 := hE.1
  have h1 := w920300.v476373.w169249 E.ℛ (by omega) (by omega) w630299 w630299 hq hX
  rw [w903466.w206583] at h1
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w735590 : 0 < E.sc.T := by linarith
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w247349 : 0 < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ w081952 (by omega : k + 5 ≠ 0)) hE.2.1
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
    have hp : E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 4))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos w735590 _) hp)) (sq_nonneg _)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [show k + 4 = (k + 2) + 2 by ring, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_pos w735590 2).ne', mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (pow_pos w247349 _) (pow_le_pow_left₀ w247349.le hZT _)
  have hy2 : w225675 (E.ℛ.w293067 (E.w740982 (E.w409180 (fun _ => σ) r)) q X) ^ 2 ≤
      w979548 m (E.w740982 (E.w409180 (fun _ => σ) r)) (E.w740982 (E.w409180 (fun _ => σ) r)) + (E.Z ^ (k + 2))⁻¹ := by
    have := (abs_le.mp h1).2
    linarith
  have w156420 := w080536 E (fun _ => σ) hrm (fun _ j => w732630 j) (fun _ j => w492202 j)
  rw [Finset.sum_const, nsmul_eq_mul] at w156420
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold w541013.A
    exact Real.coe_toNNReal _ (mul_nonneg E.g.w751549.le w247349.le)
  have w806963 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, mul_comm ((E.Z ^ k)⁻¹), ← mul_assoc, mul_inv_cancel₀ (pow_pos w247349 2).ne', one_mul]
  rw [w903466.w889675, mul_pow]
  calc (E.A : ℝ) ^ 2 * w225675 (E.ℛ.w293067 (E.w740982 (E.w409180 (fun _ => σ) r)) q X) ^ 2 ≤
        (E.A : ℝ) ^ 2 * (w979548 m (E.w740982 (E.w409180 (fun _ => σ) r)) (E.w740982 (E.w409180 (fun _ => σ) r)) +
          (E.Z ^ (k + 2))⁻¹) := mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
    _ = E.w348346 * (E.v908082.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
        rw [mul_add, w156420, ← w806963, hA]
        ring

end w920300.w541013.w777362

end
