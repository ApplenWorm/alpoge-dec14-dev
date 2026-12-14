module

public import P.M79457
public import P.M60564
public import P.M74885
public import P.M07457

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w920300.v493898.w394665
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem v761929 (w₀ : w178017 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (w925635 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L))
    (w : w178017 L) (hw : w.tov166225 = w₀.tov166225) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G)
    {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (w357697 : c₀ ≤ 1)
    (hP : ∀ P ∈ ω.S, max (Classical.choose (w482450 w₀ hgen hconj w925635)) (Classical.choose (w415031 w₀ hgen hconj))
      ≤ (P : ℝ) ∧ r < (P : ℕ))
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (w054873 : w875043 ω n k f β₀ h η) (hS : S ^ 12 ≤ h) (hG : h / c₀ ≤ G)
    {q₁ m : ℕ} [NeZero q₁] [NeZero m] (hm : Classical.choose (w415031 w₀ hgen hconj) ^ r * S ^ 30 ≤ m)
    (w226377 : (4 : ℝ) ^ r * S ^ 30 ≤ m) (w619423 : w524132 ω S n q₁)
    (w604799 : (Fintype.card w.D : ℝ) * Real.log (q₁ * m * m) ≤ S)
    {B₁ e₁ ν : ℝ} (hB₁ : 0 ≤ B₁) (he₁ : 0 ≤ e₁) (hν : 0 ≤ ν) (he : e₁ + 3 / S ≤ 1)
    (w489823 : B₁ + S ^ 31 + Classical.choose (w482450 w₀ hgen hconj w925635) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40 ≤ G)
    (w671714 : ∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)),
      w369767 (fun o i => E i o) → w225675 (w855193 w P n (fun β i => c₀ • w305071 (n := k) f h η r β i) (fun _ => s) E) ≤ ν)
    (hQ : w.v886128.v753664 ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • w305071 (n := k) f h η r ν.1 ν.2.1) (fun _ => q₁ * m * m) B₁ e₁)
    (τ : L ≃ₐ[ℚ] L) :
    w996518 w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • w599257 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁)
      (B₁ + S ^ 31 + Classical.choose (w482450 w₀ hgen hconj w925635) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40)
      (e₁ + 3 / S) := by
  classical
  have w088852 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have w871604 : 0 < S := by linarith
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have w190203 : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  haveI : NeZero (q₁ * m) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne m)⟩
  haveI : NeZero (q₁ * m * m) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne m)⟩
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have hc : Fintype.card w.D = Module.finrank ℚ L := by
      rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
    have h1 : 1 ≤ Fintype.card w.D := by
      rw [hc]
      exact Module.finrank_pos
    exact_mod_cast h1
  have w239942 : q₁ ≤ q₁ * m := Nat.le_mul_of_pos_right q₁ hm0
  have w667311 : q₁ * m ≤ q₁ * m * m := Nat.le_mul_of_pos_right _ hm0
  have h4 : 4 * S ^ 20 ≤ S ^ 80 := by
    have w264636 : (4 : ℝ) ≤ S ^ 60 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num))
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := by gcongr
      _ = S ^ 80 := by ring
  have w735668 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ), q₁ ≤ q → q ≤ q₁ * m * m →
      w.w323743 ω S n (fun _ : σ => q) := by
    intro σ _ _ q hlo hhi α
    refine ⟨?_, fun P hP' => ?_⟩
    · have w480655 : (0 : ℝ) < q := by exact_mod_cast lt_of_lt_of_le w190203 hlo
      have hle : Real.log q ≤ Real.log  ((q₁ : ℝ) * m * m) := Real.log_le_log w480655 (by exact_mod_cast hhi)
      exact le_trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) w604799
    · have w773064 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ)    : ℝ) ^ n * (4 * S ^ 20) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left h4 w773064
        _ ≤ q₁ := w619423 P hP'
        _ ≤ q := by exact_mod_cast hlo
  have w567680 : w524132 ω S n (q₁ * m) := fun P hP' => le_trans (w619423 P hP') (by exact_mod_cast w239942)
  have w683593 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := by
    intro P hP'
    have w094430 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have w773064 : ((P : ℕ) : ℝ) ^ n ≤ (q₁ : ℝ) * m * m := by
      have hb := w619423 P hP'
      have hq : (q₁ : ℝ) ≤ (q₁ : ℝ) * m * m := by exact_mod_cast le_trans w239942 w667311
      have w912229 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      nlinarith
    have w463900 : (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Real.log ((q₁ : ℝ) * m * m) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) w773064
    have w823810 : 0 ≤ Real.log ((q₁ : ℝ) * m * m) := by
      have := Real.log_natCast_nonneg (q₁ * m * m)
      push_cast at this
      exact this
    exact le_trans w463900 (le_trans (le_mul_of_one_le_left w823810 hD1) w604799)
  have w518737 : ∀ P ∈ ω.S, r < (P : ℕ) := fun P hP' => (hP P hP').2
  have w163954 : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have w589149 : (c₀ : ℝ) ≤ 1 := by exact_mod_cast w357697
  have w420040 : 1 ≤ h := w054873.2.2.2.2.2.2.1
  have w190810 := Classical.choose_spec (w482450 w₀ hgen hconj w925635)
  have w144644 := Classical.choose_spec (w415031 w₀ hgen hconj)
  have hX : 0 ≤ Classical.choose (w482450 w₀ hgen hconj w925635) *
      (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) := by
    have w383785 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have w379370 : 1 ≤ 2 * h * S ^ 5 / c₀ := by
      rw [le_div_iff₀ w163954]
      nlinarith
    have hlg : 0 ≤ Real.log (2 * h * S ^ 5 / c₀) := Real.log_nonneg w379370
    have w270960 : 0 ≤ h / c₀ := div_nonneg (by linarith) w163954.le
    exact mul_nonneg w190810.1.le (add_nonneg (mul_nonneg w270960 (sq_nonneg _)) (mul_nonneg (by positivity) hlg))
  have w259586 : 0 ≤ S ^ 40 := by positivity
  have w440743 : 0 ≤ S ^ 31 := by positivity
  have w736657 : B₁ ≤ G := by linarith
  have w133543 : B₁ + S ^ 31 ≤ G := by linarith
  have w114572 : 0 < S⁻¹ := inv_pos.mpr w871604
  have w018517 : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) w088852
  have w639091 : (0 : ℝ) ≤ S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := pow_le_pow_of_le_one w114572.le (by linarith) (by norm_num)
  have hδ2 : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := by
    have : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 = (4 * S⁻¹) * S⁻¹ ^ 10 := by ring
    rw [this]
    exact mul_le_of_le_one_left w639091 (by linarith)
  have w540849 : 3 * S ^ 5 + 20 ≤ S ^ 6 := by
    have w383785 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : S ^ 6 = S * S ^ 5 := by ring
    rw [this]
    nlinarith
  have hiS : 0 ≤ 1 / S := by positivity
  have w803891 : 3 / S = 3 * (1 / S) := by ring
  have w401343 : w883580.w323743 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₁ * m * m) := by
    intro α
    obtain ⟨h1, h2⟩ := (w735668 (σ := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) (q₁ * m * m)
      (le_trans w239942 w667311) le_rfl) α
    exact ⟨le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hD1) h1, h2⟩
  have w459568 := w190810.2 w hw hreg (fun P hP' => le_trans (le_max_left _ _) (hP P hP').1) f h η hc₀ w357697 hcard w518737
    w054873 hS hG (q₂ := q₁ * m) w567680 (w735668 (q₁ * m) w239942 w667311) (one_le_pow₀ hS1) le_rfl w133543 (by linarith)
    (by linarith) (by positivity) hδ1 hν w671714
    (fun v hv1 w677075 => enter hreg f h η hc₀ w357697 hcard w518737 (q₂ := q₁ * m) (q₃ := q₁ * m * m) (m := m) rfl w567680 w226377
      (w735668 (q₁ * m) w239942 w667311) w401343
      (w878180.w953827 w f h η w357697 hcard w054873 w683593) w736657 (by linarith) hQ v ⟨hv1, w677075⟩) τ
  have w568668 := w144644.2 w hw hreg (fun P hP' => le_trans (le_max_right _ _) (hP P hP').1) f h η hc₀ w357697 hcard w518737
    w054873 (q₁ := q₁) (q₂ := q₁ * m) (m := m) rfl hm w619423 (w735668 q₁ le_rfl (le_trans w239942 w667311))
    (w735668 (q₁ * m) w239942 w667311) (w878180.w406402 w.w012600 f h η w357697 hcard w054873 w683593) w540849 w489823 (by positivity)
    (by linarith) hδ2 τ w459568
  have w166399 : e₁ + 1 / S + 1 / S + 1 / S = e₁ + 3 / S := by ring
  rw [← w166399]
  exact w568668

end w920300.v493898.w394665
