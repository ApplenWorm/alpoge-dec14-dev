module

public import P.M53389
public import P.M69870
public import P.M42384
import P.M54430
import P.M87313
import P.M51302
import P.M00286

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w691244
open w357961 w357961.w080701 w903466 w904492

variable (w : w178017) {ω : v052466} {n : ℕ} {T w139207 lo hi w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (c : Fin k → ℤ) (D : w904492.v999155 w.A.M k)

private theorem w085306 {n : ℕ} {σ : Type} [Fintype σ] {b : σ → ℕ → ℝ → ℝ≥0} {w139207 T w838590 : ℝ}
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

theorem w901505 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, w849085 n (b α))
    (w342570 : 100 ≤ w139207) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207) (he₁ : e₁ ≤ w139207)
    (w065041 : w139207 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < w838590)
    (w884369 : ∀ P ∈ ω.S, w838590 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) (hV : ∀ α, Loc (V α))
    (w058702 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V)
    (hτ : 0 ≤ τ) (w727537 : τ ≤ w453407) (w052836 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * w453407 ≤ 1 / 2)
    (hc : Function.Injective c) (w463900 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (w968356 : ω.w953472 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = w320320 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.w152852 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ w808611 n b ∧ √(w808611 n b) ≤ w139207 * T ∧ (∀ v, w225675 (D.z v) ≤ √(w808611 n b) + e₁) := by
  obtain ⟨P₀, w724075, -⟩ := v052466.w953472.exists ω
    (v052466.w064037 ω (Q := fun _ => True) fun _ _ => trivial) (by norm_num)
  have hnb := w085306 w536209 hsupp hcard (fun h1 => le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [h1]) (w884369 P₀ w724075)) (Nat.cast_nonneg n))
    (hn P₀ w724075)) (by linarith only [hT]) (by linarith only [w342570])
  refine ⟨hnb.1, hnb.2, ?_⟩
  intro v
  have w316566 : ε + ε < 1 := by
    rcases le_or_gt ε 0 with h0 | h0
    · linarith only [h0]
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have h5 : 5 * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hk']) h0.le
      linarith only [h5, hε]
  obtain ⟨P, w572634, w468597, w516375⟩ := v052466.w953472.exists ω (v052466.w953472.v873474 ω (w833458 v) w968356) w316566
  obtain ⟨E, hE⟩ := w058702 P w572634
  have hd := w468597 E hE
  have hr : w225675 (w.A.w420401 P (D.z v)) = w225675 (D.z v) := v746865.w466093 P _
  set L := w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) with hL
  have w452441 : w225675 L ≤ √(w808611 n b) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · classical
      have w618006 : Fact (P : ℕ).Prime := ⟨P.2⟩
      set N : Finset (OnePoint (ZMod (P : ℕ))) :=
        Finset.univ.image fun u : Fin k => ((c u : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with w902749
      have w291209 : N.card = k := by
        rw [w902749, Finset.card_image_of_injective _ (fun x y h => w516375 (OnePoint.coe_injective h)),
          Finset.card_univ, Fintype.card_fin]
      have w814082 : OnePoint.infty ∉ N := by
        simp [w902749]
      have w184070 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ) := fun α m μ h =>
        ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (w884369 P w572634)⟩
      have hwb := w159446 (w.sys P h7) j b N w.w012600 (by linarith only [hT]) (hn P w572634) hcard hb w536209 w184070 hint w814082
        (by rw [w291209]; exact hk) (by rw [w291209]; exact w328243) hlo hlh hhi E hE.1
      have h2 := hwb.2.1 (c v)
      rw [(w823429 w.w012600 b hb w184070).1] at h2
      have w102878 : L = (w.core P).v133105 (w839212 (w.sys P h7) n b E none (some (.inr j)) (c v)) := by
        rw [hL, w178017.w220655 w P h7]
        rfl
      rw [w102878, ((w.core P).w870966 _ 0).2, ← h2, Real.sqrt_sq (w603083 _)]
    · have h0 : L = 0 := by
        rw [hL]
        unfold w178017.v896483
        exact w728385 fun α _ => by simp [w178017.v439092, h7]
      rw [h0]
      have : w225675 (0 : (w.A.res P).M.F) = 0 := dist_self _
      rw [this]
      exact Real.sqrt_nonneg _
  calc w225675 (D.z v) = w225675 (w.A.w420401 P (D.z v)) := hr.symm
    _ ≤ dist (w.A.w420401 P (D.z v)) L + w225675 L := dist_triangle _ _ _
    _ ≤ e₁ + √(w808611 n b) := add_le_add hd w452441
    _ = √(w808611 n b) + e₁ := add_comm _ _

end w883580.w691244
