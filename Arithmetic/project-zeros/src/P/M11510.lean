module
public import P.M98280
public import P.M82320
import P.M75066
import P.M65481
import P.M15640
import P.M67933
import P.M16185
import P.M32488
import P.M52274
import P.M53889
import P.M54723

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w767571

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

open Classical in
theorem v288850 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w914655 : Φ × Fin (r + 1) → w189047},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    (∀ α j k, (w914655 α j k : ℝ) ≤ r * ((w914655 α j k : ℝ) - w914655 α (j + 1) k)) →
    (∀ α j k, w914655 α j k ≤ v599355.w929785 r η k₀ α.2 j k) → (∀ α j k, ¬ v599355.w864605 η k → w914655 α j k = 0) →
    sc.ω.w953472 (1 / 8) fun P => ∀ E : w131897 → w386538 Φ β r → ZMod ((P : ℕ) ^ sc.n), w369767 E →
      dist (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (w841399 h * w288658 β r))⁻¹ •
        v812354 (P : ℕ) (Finset.univ.image fun i : Fin 3 => v617641.v500975 (P : ℕ) (some (w592841 i)))
          (v173046.w726541 P sc.n w592841 (fun i => some (w592841 i)) (Real.toNNReal (w841399 h * w288658 β r))
            (fun _ => (w288658 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => w438565.w327204 h η β r w914655) E)
          (v173046.w917994 (P : ℕ) (0, 1)) : (w.core P).W'.M.F))
        ((1 : ℝ≥0) • v173046.w720366 P sc.n (fun φ l => (w459410 (β := β) h η w914655 (φ, l)).w321324 h η) E (some 0)) ≤
      (C * w648824.v670591 sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
  obtain ⟨c₄, h₄⟩ := w210008.w066339
  obtain ⟨c₁, h₁⟩ := w210008.w835135
  obtain ⟨c₆, h₆⟩ := w210008.w723908
  refine ⟨max c₄ (max c₁ c₆), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w914655 hN w907243 hst hle hoff
  have w122997 := w907243.mono (le_max_left c₄ (max c₁ c₆))
  have hR₁ := w907243.mono ((le_max_left c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  have w592198 := w907243.mono ((le_max_right c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  obtain ⟨w198414, w407437, w691230⟩ := h₆ hN w592198 hst hle hoff
  refine v052466.w953472.mono (ω := sc.ω) (v052466.w064037 (ω := sc.ω) fun P hP => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have w134757 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  obtain ⟨w518737, -, -, -, -, w998374, w032394⟩ := h₄ hN w122997 P hP
  obtain ⟨hcard, w167635, ℓ, w264530, hℓ⟩ := w210008.w599563 P w134757
  choose L w364312 w836084 hLc w131314 using h₁ hN hR₁ hst hle hoff P hP
  have hr : 1 ≤ r := hN.w879364
  have hη : 0 < η := hN.w890138
  have hh : 0 < h := hN.h_pos
  have w437021 : 0 ≤ w841399 h := by unfold w841399; positivity
  have w972628 : ∀ α, (L α).a = Real.toNNReal (w841399 h) := fun α => by rw [← w364312 α, Real.toNNReal_coe]
  have hX : v812354 (P : ℕ) (Finset.univ.image fun i : Fin 3 => v617641.v500975 (P : ℕ) (some (w592841 i)))
        (v173046.w726541 P sc.n w592841 (fun i => some (w592841 i)) (Real.toNNReal (w841399 h * w288658 β r))
          (fun _ => (w288658 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => w438565.w327204 h η β r w914655) E)
        (v173046.w917994 (P : ℕ) (0, 1)) =
      v812354 (P : ℕ) (Finset.univ.image fun i : Fin 3 => v617641.v500975 (P : ℕ) (some (w592841 i)))
        (fun v => w381257 Finset.univ fun b => w497057 (w.sys P w134757) sc.n ((L b).a • v493898.w631223 (w021946 β r) (L b).b (L b).c)
          (fun o l => E o (b, l)) (ℓ v)) (v617641.v500975 (P : ℕ) (some 0)) := by
    rw [w210008.w332561 P w134757 _ _ _ _ w198414 hE ℓ hℓ, w167635]
    simp only [w210008.w438288 hr, w972628, w836084, hLc]
  have w203289 := w210008.w385751 (w.sys P w134757) w.w012600 sc.w098468 w134757 w518737 L hcard ℓ w264530
    (fun b j μ hμ => w131314 b j μ hμ) hE (some 0)
  rw [← hX] at w203289
  simp only [w972628, w836084, hLc, Real.coe_toNNReal _ w437021] at w203289
  have hK : (w381257 Finset.univ fun b => w497057 (w.sys P w134757) sc.n
        (w651662.w186447 (w021946 β r) (w841399 h) ((w914655 b).w321324 h η) (w189047.w321324 (fun j k => (r : ℝ≥0) * w914655 b j k) h η))
        (fun o l => E o (b, l)) (some 0)) =
      v173046.w720366 (w := w) P sc.n (fun b => w651662.w186447 (w021946 β r) (w841399 h) ((w914655 b).w321324 h η)
        (w189047.w321324 (fun j k => (r : ℝ≥0) * w914655 b j k) h η)) E (some 0) := by
    unfold v173046.w720366
    rw [dif_pos w134757]
  rw [hK] at w203289
  have w896231 := w210008.w422544 (w := w) P _ (fun φ l => (w459410 (β := β) h η w914655 (φ, l)).w321324 h η)
    w407437 w691230 ((((3 : ℕ) : ℝ≥0) * Real.toNNReal (w841399 h * w288658 β r))⁻¹) (by positivity : (0 : ℝ) ≤ 10 * η)
    (fun φ l j μ => w210008.w703381 hN hle hoff φ l j μ) hE
  rw [one_smul]
  refine (dist_triangle _ (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (w841399 h * w288658 β r))⁻¹) •
    v173046.w720366 (w := w) P sc.n (fun b => w651662.w186447 (w021946 β r) (w841399 h) ((w914655 b).w321324 h η)
      (w189047.w321324 (fun j k => (r : ℝ≥0) * w914655 b j k) h η)) E (some 0)) _).trans ?_
  refine (add_le_add ((w210008.v638665 P _ _ _).trans
    (mul_le_mul_of_nonneg_left w203289 (by positivity))) w896231).trans ?_
  have w653026 : (1 : ℝ) ≤ w288658 β r := by
    have : 1 ≤ w288658 β r := by unfold w288658; omega
    exact_mod_cast this
  have hA : (0 : ℝ) < 3 * w841399 h * (w288658 β r : ℝ) := by unfold w841399; positivity
  have w000344 : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (w841399 h * w288658 β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * w841399 h * (w288658 β r : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  rw [w000344]
  have w117508 : Fintype.card (w386538 Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (w021946 β r + 1) := by
    simp [w386538, Fintype.card_prod]
  have w332441 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (w386538 Φ β r) : ℝ) := by
    rw [w117508]
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have w646646 : (0 : ℝ) ≤ (Fintype.card (w386538 Φ β r) : ℝ) := Nat.cast_nonneg _
  have w432643 : (Fintype.card (w386538 Φ β r) : ℝ) ≤ ((Fintype.card (w386538 Φ β r) : ℝ) + 1) *
      Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (w386538 Φ β r)) with h0 | hpos
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ (Fintype.card (w386538 Φ β r) : ℝ) := by exact_mod_cast hpos
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_one] at h2
      nlinarith
  have hs0 : 0 ≤ Real.sqrt (w651662.w739605 (P : ℕ) (w021946 β r) sc.n) := Real.sqrt_nonneg _
  have w630804 : 0 ≤ Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) := Real.sqrt_nonneg _
  have w456038 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (w651662.w739605 (P : ℕ) (w021946 β r) sc.n) ≤
      ((Fintype.card (w386538 Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (w386538 Φ β r)) *
        Real.sqrt (w651662.w739605 (P : ℕ) (w021946 β r) sc.n) :=
    mul_le_mul_of_nonneg_right (w332441.trans w432643) hs0
  have w475049 : ((Fintype.card (w386538 Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (w386538 Φ β r)) *
        Real.sqrt (w651662.w739605 (P : ℕ) (w021946 β r) sc.n) ≤
      Real.sqrt (Fintype.card (w386538 Φ β r)) * (w648824.v670591 sc 1 * (3 * w841399 h * (w288658 β r : ℝ))) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left w032394 w630804]
  have w303567 : (3 * w841399 h * (w288658 β r : ℝ))⁻¹ *
      ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (w651662.w739605 (P : ℕ) (w021946 β r) sc.n)) ≤
      w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) / 2 := by
    rw [inv_mul_le_iff₀ hA]
    nlinarith [w456038, w475049]
  have w117542 : w648824.v670591 sc 1 ≤ w648824.v670591 sc 5 := by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.w487912]) (by norm_num)
  have w931234 : 0 ≤ w648824.v670591 sc 1 := by unfold w648824.v670591; exact Real.rpow_nonneg (by linarith [sc.w487912]) _
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (le_trans (by norm_num) w134757)
  have hx0 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have w719298 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ r * Θ := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (w386538 Φ β r) : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ))) ≤
      Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) := by
    rw [Real.sqrt_mul w646646, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt w719298) w630804
  have w824431 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 10 * η)
  have w353047 := mul_le_mul_of_nonneg_right w117542 w630804
  nlinarith [w303567, w824431, w353047, w630804, w931234]

end w920300.v468098.w767571
