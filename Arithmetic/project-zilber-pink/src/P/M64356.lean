module
public import P.M64671
import P.M78575
import P.M42796
import P.M87313
import P.M51302
import P.M00286

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : w178017 L} {ω : v052466} {n : ℕ} {T w139207 w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {w501155 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L}
  {cN : Fin k → ℤ} {D : w904492.v999155 w.W.M k}

private theorem w845036 {n : ℕ} {σ : Type} [Fintype σ] {b : σ → ℕ → ℝ → ℝ≥0} {w139207 T w838590 : ℝ}
    (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < w838590) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (w949927 : 1 < w838590 → n * Real.log w838590 ≤ T) (hT : 0 ≤ T) (w354103 : 0 ≤ w139207) :
    0 ≤ w808611 n b ∧ √(w808611 n b) ≤ w139207 * T := by
  classical
  have w220495 : ∀ α m, 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ := by
    intro α m
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hnn : 0 ≤ w808611 n b := by
    unfold w808611 w081091
    exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => w220495 α m
  refine ⟨hnn, ?_⟩
  have w618193 : 0 ≤ w139207 * T := mul_nonneg w354103 hT
  rw [← Real.sqrt_sq w618193]
  apply Real.sqrt_le_sqrt
  rcases le_or_gt w838590 1 with hlo | hlo
  · have hz : ∀ α m μ, b α m μ = 0 := by
      intro α m μ
      by_contra h
      have := hsupp α m μ h
      linarith [this.1, this.2]
    have h0 : w808611 n b = 0 := by
      unfold w808611 w081091
      simp [hz]
    rw [h0]
    positivity
  · have hL : 0 ≤ Real.log w838590 := Real.log_nonneg hlo.le
    have w168678 : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 1 w838590) := by
      have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc 1 w838590) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le one_pos hx.1)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    have hgi : MeasureTheory.Integrable (fun μ : ℝ => w139207 ^ 2 * (Set.Ioo 1 w838590).indicator (fun x => x⁻¹) μ)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 w168678).restrict).const_mul _
    have w617295 : ∫ μ in Set.Ioi (0 : ℝ), w139207 ^ 2 * (Set.Ioo 1 w838590).indicator (fun x => x⁻¹) μ =
        w139207 ^ 2 * Real.log w838590 := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.2 (show Set.Ioo (1 : ℝ) w838590 ⊆ Set.Ioi 0 from fun x hx => lt_trans one_pos hx.1),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlo.le,
        integral_inv_of_pos one_pos (lt_trans one_pos hlo), div_one]
    have hint : ∀ α m, ∫ μ in Set.Ioi (0 : ℝ), (b α m μ : ℝ) * b α m μ / μ ≤ w139207 ^ 2 * Real.log w838590 := by
      intro α m
      rw [← w617295]
      refine MeasureTheory.integral_mono_of_nonneg ?_ hgi ?_
      · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ =>
          div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
      · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
        by_cases hm : μ ∈ Set.Ioo 1 w838590
        · simp only [Set.indicator, hm, ite_true]
          have h0 : (0 : ℝ) ≤ b α m μ := NNReal.coe_nonneg _
          have h1 := w536209 α m μ
          have hinv : 0 ≤ μ⁻¹ := inv_nonneg.2 (le_of_lt hμ)
          have hsq : (b α m μ : ℝ) * b α m μ ≤ w139207 ^ 2 := by nlinarith
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hsq hinv
        · have w055743 : b α m μ = 0 := by
            by_contra h
            exact hm (hsupp α m μ h)
          simp [Set.indicator, hm, w055743]
    have w607361 : 0 ≤ (n : ℝ) * Real.log w838590 := mul_nonneg (Nat.cast_nonneg _) hL
    calc w808611 n b ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, w139207 ^ 2 * Real.log w838590 := by
          unfold w808611 w081091
          exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ => hint α m
      _ = (Fintype.card σ : ℝ) * (w139207 ^ 2 * ((n : ℝ) * Real.log w838590)) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ T * (w139207 ^ 2 * T) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left (w949927 hlo) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) w607361) hT
      _ = (w139207 * T) ^ 2 := by ring


private theorem w857691 (hI : w450954 w ω n T w139207 w838590 τ w453407 ε e₁ R B j w501155 b k V cN D) :
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]
  have h := hI.hcard
  rw [Fintype.card_prod, hG]
  push_cast
  linarith only [h]

theorem w057671 (hI : w450954 w ω n T w139207 w838590 τ w453407 ε e₁ R B j w501155 b k V cN D) :
    0 ≤ w808611 n b ∧ √(w808611 n b) ≤ w139207 * T ∧ ∀ v, w225675 (D.z v) ≤ √(w808611 n b) + e₁ := by
  classical
  have hT := hI.hT
  have w349006 := w857691 hI
  obtain ⟨P₀, w724075, -⟩ := v052466.w953472.exists ω
    (v052466.w064037 ω (Q := fun _ => True) fun _ _ => trivial) (by norm_num)
  have hnb := w845036 hI.w536209 hI.hsupp w349006 (fun h1 => le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h1]) (hI.w884369 P₀ w724075)) (Nat.cast_nonneg n))
    (hI.hn P₀ w724075)) (by linarith only [hT]) (by linarith only [hI.w342570])
  refine ⟨hnb.1, hnb.2, ?_⟩
  intro v
  have w316566 : ε + ε < 1 := by
    rcases le_or_gt ε 0 with h0 | h0
    · linarith only [h0]
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
      have h5 : 5 * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk']) h0.le
      linarith only [h5, hI.hε]
  obtain ⟨P, w572634, w468597, w516375⟩ := v052466.w953472.exists ω (v052466.w953472.v873474 ω (hI.w833458 v) hI.w968356) w316566
  obtain ⟨E, hE⟩ := hI.w058702 P w572634
  have hd := w468597 E hE
  have w140879 : P ∈ w.w467740 := hI.hω w572634
  have hr : w225675 (w.v040221 P (D.z v)) = w225675 (D.z v) := (w.w986725 w140879 (D.z v)).2
  set X := w.v886128.v896483 P n b (w026286 E (none, w501155) (some (.inr j), w501155) (cN v : ZMod ((P : ℕ) ^ n))) with hX
  have w876650 : w225675 X ≤ √(w808611 n b) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have w618006 : Fact (P : ℕ).Prime := ⟨P.2⟩
      set N : Finset (OnePoint (ZMod (P : ℕ))) :=
        Finset.univ.image fun u : Fin k => ((cN u : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with w902749
      have w291209 : N.card = k := by
        rw [w902749, Finset.card_image_of_injective _ (fun x y h => w516375 (OnePoint.coe_injective h)),
          Finset.card_univ, Fintype.card_fin]
      have w814082 : OnePoint.infty ∉ N := by
        simp [w902749]
      have w184070 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ) := fun α m μ h =>
        ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.w884369 P w572634)⟩
      have hij : ((none, w501155) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), w501155) := by simp
      have hwb := w970150 (w.sys P h7) b N w.w012600 (by linarith only [hT]) (hI.hn P w572634) hij w349006
        hI.hb hI.w536209 w184070 hI.hint w814082 (by rw [w291209]; exact hI.hk) (by rw [w291209]; exact hI.w328243)
        (by linarith only [hI.w342570]) E (by convert hE.1)
      have h2 := hwb.2.1 (cN v)
      rw [(w823429 w.w012600 b hI.hb w184070).1] at h2
      have w522222 : X = (w.core P).v133105 (w839212 (w.sys P h7) n b E (none, w501155) (some (.inr j), w501155) (cN v)) := by
        rw [hX, w178017.w220655 w.v886128 P h7]
        rfl
      rw [w522222]
      refine le_of_eq (((w.core P).w870966 _ 0).2.trans ?_)
      rw [← h2, Real.sqrt_sq (w603083 _)]
    · have h0 : X = 0 := by
        rw [hX]
        unfold w883580.w178017.v896483
        exact w728385 fun α _ => by simp [w883580.w178017.v439092, h7]
      rw [h0]
      exact (show w225675 _ = (0 : ℝ) from dist_self _).le.trans (Real.sqrt_nonneg _)
  calc w225675 (D.z v) = w225675 (w.v040221 P (D.z v)) := hr.symm
    _ ≤ dist (w.v040221 P (D.z v)) X + w225675 X := dist_triangle _ _ _
    _ ≤ e₁ + √(w808611 n b) := add_le_add hd w876650
    _ = √(w808611 n b) + e₁ := add_comm _ _

end w883580.Field.v690086
