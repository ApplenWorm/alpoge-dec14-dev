module
public import P.M95510
public import P.M88502
public import P.M14995
public import P.M51302
public import P.M56492

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w560852 (w : w178017 L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.v040221 P (c • y) = c • w.v040221 P y := by
  unfold w178017.v040221
  split_ifs with hP
  · exact w507421.w817772 _ c y
  · simp

private theorem w844343 {S G : ℝ} (hS : 100 ≤ S) (hG : S ^ 9 ≤ G) :
    1 ≤ G ∧ 1000 * S ^ 3 ≤ G ^ 2 ∧ 2 * S ^ 3 ≤ G ^ 2 ∧ 3 * G + 4 * 10 ^ 5 * S ^ 5 ≤ G ^ 2 := by
  have hS1 : 1 ≤ S := by linarith
  have w620640 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have w728164 : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have w911673 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢
    linarith
  have w417284 : 1 ≤ G := by linarith
  have w633919 : 10 ^ 6 * G ≤ G ^ 2 := by nlinarith
  refine ⟨w417284, by linarith, by linarith, by linarith⟩

private theorem w979695 {S c : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 10)) ∧ S * (20 * S * (1 + Real.log (S / S⁻¹ ^ 10))) ≤ 240 * S ^ 3 ∧
      0 ≤ c * (S + 1) ∧ S * (c * (S + 1)) ≤ 2 * c * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have he : S / S⁻¹ ^ 10 = S ^ 11 := by field_simp
  have hl : Real.log (S / S⁻¹ ^ 10) = 11 * Real.log S := by rw [he, Real.log_pow]; norm_num
  have w308160 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w239942 : Real.log S ≤ S := by linarith [Real.log_le_sub_one_of_pos hS0]
  rw [hl]
  have w962639 : S ≤ S ^ 2 := by nlinarith
  refine ⟨by positivity, ?_, by positivity, by nlinarith [mul_le_mul_of_nonneg_left w962639 hc0]⟩
  have : 1 + 11 * Real.log S ≤ 12 * S := by linarith
  have w739633 : 0 ≤ 20 * S * S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this w739633]

private theorem w102883 (w : w178017 L) {a : w.W.M.F} {R w260298 S δ : ℝ} (ha : w.IsRat a R w260298) (hR : 0 ≤ R)
    (w081617 : 0 ≤ w260298) {v : ∀ P : Nat.Primes, (w.A.res P).M.F} (w573381 : ∀ P ∈ w.w467740, dist (w.v040221 P a) (v P) ≤ δ)
    {c : ℝ≥0} (hc : (c : ℝ) ≤ S) :
    w.IsRat (c • a) (S * R) (S * w260298) ∧ ∀ P ∈ w.w467740, dist (w.v040221 P (c • a)) (c • v P) ≤ S * δ := by
  refine ⟨(ha.smul c).mono (mul_le_mul_of_nonneg_right hc hR) (mul_le_mul_of_nonneg_right hc w081617),
    fun P hP => ?_⟩
  rw [w560852, w903466.v039638]
  exact mul_le_mul hc (w573381 P hP) dist_nonneg ((NNReal.coe_nonneg c).trans hc)

private theorem w823686 (w : w178017 L) (ω : v052466) (hω : w.w231743 ω) {Q δ : ℝ} (hQ : 100 ≤ Q) (w645461 : w.w809109 ≤ Q)
    (hδ : 1 / Q ≤ δ) (hδ₁ : δ ≤ 1) (hΛ : Q ^ 10 ≤ ω.Λ) {c b : w.W.M.F} {w007812 w494532 w708367 w808137 : ℝ} (w797648 : w007812 ≤ Q)
    (hRb : w494532 ≤ Q) (hBc : w708367 ≤ Q) (w287275 : w808137 ≤ Q) (hc : w.IsRat c w007812 w708367) (hb : w.IsRat b w494532 w808137)
    {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.w953472 ε fun P => dist (w.v040221 P c) (t P) ≤ e) (hbu : ∀ P ∈ w.w467740, dist (w.v040221 P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' (w007812 + w494532 + δ) (w708367 + w808137 + 10 * w.w809109 * (w007812 + w494532 + 1) * Real.log Q) ∧
      ω.w953472 (ε + δ) fun P => dist (w.v040221 P c') (t P ⊞₂ u P) ≤ e + e' + δ := by
  obtain ⟨c', hc', -, hm⟩ := w429240 w ω hω hQ w645461 hδ hδ₁ w797648 hRb hBc w287275 hΛ hc hb
  refine ⟨c', hc', v052466.w953472.mono ω (v052466.w953472.v873474 ω hct hm) le_rfl fun P hP h => ?_⟩
  obtain ⟨h1, h2, -⟩ := h
  have h3 := w933315 (w.v040221 P c) (w.v040221 P b) (t P) (u P)
  have h4 := dist_triangle (w.v040221 P c') (w.v040221 P c ⊞₂ w.v040221 P b) (t P ⊞₂ u P)
  linarith [hbu P (hω hP)]

private theorem w615555 {S L δ B R H k c : ℝ} (hS : 100 ≤ S) (w262360 : 0 ≤ L) (hL : L ≤ 2 * S) (hδ : δ ≤ 1)
    (w809222 : k ≤ 3) (hc0 : 0 ≤ c) (hR : R ≤ (1 + 250 * k) * S ^ 3) (hH : H ≤ B + k * (10 ^ 5 * c) * S ^ 4) :
    R + 240 * S ^ 3 + δ ≤ (1 + 250 * (k + 1)) * S ^ 3 ∧
      H + 2 * c * S ^ 2 + 10 * c * (R + 240 * S ^ 3 + 1) * L ≤ B + (k + 1) * (10 ^ 5 * c) * S ^ 4 := by
  have w578794 : 1 ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have hk' := mul_le_mul_of_nonneg_right w809222 (by positivity : (0 : ℝ) ≤ S ^ 3)
  have hX : R + 240 * S ^ 3 + 1 ≤ 992 * S ^ 3 := by nlinarith
  have w430777 : (R + 240 * S ^ 3 + 1) * L ≤ 992 * S ^ 3 * (2 * S) :=
    (mul_le_mul_of_nonneg_right hX w262360).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have w754179 : 10 * c * ((R + 240 * S ^ 3 + 1) * L) ≤ 10 * c * (992 * S ^ 3 * (2 * S)) :=
    mul_le_mul_of_nonneg_left w430777 (by positivity)
  have w724196 : 2 * S ^ 2 + 10 * (992 * S ^ 3 * (2 * S)) ≤ 10 ^ 5 * S ^ 4 := by
    have : S ^ 3 * S = S ^ 4 := by ring
    have w777271 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hcp := mul_le_mul_of_nonneg_left w724196 hc0
  have e1 : 10 * c * (R + 240 * S ^ 3 + 1) * L = 10 * c * ((R + 240 * S ^ 3 + 1) * L) := by ring
  rw [e1]
  nlinarith

private theorem v473531 (w : w178017 L) (ω : v052466) (hω : w.w231743 ω) {S G B k : ℝ} (hS : 100 ≤ S)
    (w234599 : w.w809109 ≤ S) (w756733 : S ^ 9 ≤ G) (hB : B ≤ 3 * G) (w463900 : Real.log G ≤ S) (hΛ : G ^ 1000 ≤ ω.Λ)
    (w809222 : k ≤ 3) {c b : w.W.M.F}
    (hc : w.IsRat c ((1 + 250 * k) * S ^ 3) (B + k * (10 ^ 5 * w.w809109) * S ^ 4))
    (hb : w.IsRat b (240 * S ^ 3) (2 * w.w809109 * S ^ 2)) {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.w953472 ε fun P => dist (w.v040221 P c) (t P) ≤ e) (hbu : ∀ P ∈ w.w467740, dist (w.v040221 P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' ((1 + 250 * (k + 1)) * S ^ 3) (B + (k + 1) * (10 ^ 5 * w.w809109) * S ^ 4) ∧
      ω.w953472 (ε + S⁻¹ ^ 10) fun P => dist (w.v040221 P c') (t P ⊞₂ u P) ≤ e + e' + S⁻¹ ^ 10 := by
  obtain ⟨w417284, w861167, w441352, w489823⟩ := w844343 hS w756733
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc0 : 0 ≤ w.w809109 := by have := w.w949725.hundred; linarith
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have w578794 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
  have hQ : 100 ≤ G ^ 2 := by linarith
  have w915001 : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
  have w645461 : w.w809109 ≤ G ^ 2 := by linarith
  have w230354 : 1 / G ^ 2 ≤ S⁻¹ ^ 10 := by
    have w754179 : S ^ 10 ≤ G ^ 2 := by
      calc S ^ 10 = (S ^ 5) ^ 2 := by ring
        _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 9)).trans w756733) 2
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) w754179
  have w917828 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    calc (G ^ 2) ^ 10 = G ^ 20 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ w417284 (by norm_num)
      _ ≤ ω.Λ := hΛ
  have w262360 : 0 ≤ Real.log (G ^ 2) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have w478058 : (0 : ℝ) ≤ S ^ 3 := by positivity
  have w224482 : (0 : ℝ) ≤ S ^ 4 := by positivity
  have w566895 : w.w809109 * S ^ 4 ≤ S ^ 5 := by
    have : S ^ 5 = S * S ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right w234599 w224482
  have w532320 : k * (10 ^ 5 * w.w809109) * S ^ 4 ≤ 3 * 10 ^ 5 * S ^ 5 ∨ k * (10 ^ 5 * w.w809109) * S ^ 4 ≤ 0 := by
    rcases le_or_gt 0 k with hk | hk
    · left
      have h1 : k * (w.w809109 * S ^ 4) ≤ 3 * S ^ 5 :=
        (mul_le_mul_of_nonneg_left w566895 hk).trans (mul_le_mul_of_nonneg_right w809222 (by positivity))
      nlinarith
    · right
      have : 0 ≤ 10 ^ 5 * w.w809109 * S ^ 4 := by positivity
      nlinarith
  have w797648 : (1 + 250 * k) * S ^ 3 ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right w809222 w478058]
  have hBc : B + k * (10 ^ 5 * w.w809109) * S ^ 4 ≤ G ^ 2 := by
    have h5 : 0 ≤ S ^ 5 := by positivity
    rcases w532320 with h | h <;> nlinarith
  have w287275 : 2 * w.w809109 * S ^ 2 ≤ G ^ 2 := by
    have : w.w809109 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right w234599 (by positivity)
    have e : S * S ^ 2 = S ^ 3 := by ring
    linarith
  obtain ⟨c', hc', hm⟩ :=
    w823686 w ω hω hQ w645461 w230354 hδ1 w917828 w797648 (by linarith) hBc w287275 hc hb hct hbu
  obtain ⟨h1, h2⟩ := w615555 (B := B) (c := w.w809109) hS w262360 hL hδ1 w809222 hc0 le_rfl le_rfl
  refine ⟨c', hc'.mono h1 ?_, hm⟩
  linarith

private theorem w735426 {S c : ℝ} (hS : 100 ≤ S) (w234599 : c ≤ S) :
    1001 * S ^ 3 ≤ S ^ 7 ∧ 4 * (10 ^ 5 * c) * S ^ 4 ≤ S ^ 30 ∧ 4 * S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * (S * S⁻¹ ^ 10 + S⁻¹ ^ 10) ≤ S⁻¹ ^ 8 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
    have : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    nlinarith
  have h5 : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
    have : S ^ 5 = S ^ 4 * S := by ring
    nlinarith
  have w731073 : S ^ 5 ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
  have hu0 : 0 < S⁻¹ := by positivity
  have hu : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have w240064 : S * S⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have w927355 : 0 ≤ S⁻¹ ^ 8 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 3)]
  · have w566895 : c * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right w234599 (by positivity)
    have w574061 : S * S ^ 4 = S ^ 5 := by ring
    have : S ^ 30 = S ^ 5 * S ^ 25 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 5)]
  · have : S⁻¹ ^ 10 = S⁻¹ ^ 9 * S⁻¹ := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S⁻¹ ^ 9)]
  · have e1 : S * S⁻¹ ^ 10 = S⁻¹ ^ 8 * S⁻¹ := by
      calc S * S⁻¹ ^ 10 = (S * S⁻¹) * (S⁻¹ ^ 8 * S⁻¹) := by ring
        _ = S⁻¹ ^ 8 * S⁻¹ := by rw [w240064, one_mul]
    have e2 : S⁻¹ ^ 10 = S⁻¹ ^ 8 * (S⁻¹ * S⁻¹) := by ring
    rw [e1, e2]
    have : S⁻¹ * S⁻¹ ≤ S⁻¹ := by nlinarith
    nlinarith

theorem w178017.w537681 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {y₀ : w.W.M.F}
    {B : ℝ} (hy₀ : w.IsRat y₀ (S ^ 3) B) (hB : B ≤ 3 * G) {Γ Γ' : Type} {Z : w131897 → Γ} {X' : w131897 → Γ'}
    (w512847 : Loc Z) (hX' : Loc X') (w523757 : H Z ≤ S ^ 2) (w674471 : H X' ≤ S ^ 2) {I I' : Finset v642603}
    (hI : H (w886509 I) ≤ S ^ 2) (hI' : H (w886509 I') ≤ S ^ 2) {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hT : (T : ℝ) ≤ S) :
    ∃ y, w.IsRat y (S ^ 7) (B + S ^ 30) ∧ ω.w953472 (S⁻¹ ^ 9) fun P =>
      dist (w.v040221 P y) ((((w.v040221 P y₀ ⊞₂ θ • w851296 (w.A.res P) X') ⊞₂ T • w851296 (w.A.res P) Z) ⊞₂
        T • w457746 (w.A.res P) I) ⊞₂ θ • w457746 (w.A.res P) I') ≤ S⁻¹ ^ 8 := by
  obtain ⟨⟨hS, w903318, w817782, hΛ⟩, hω, w450995⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w877290 := w.w949725.hundred
  have hc0 : 0 ≤ w.w809109 := by linarith
  have w234599 : w.w809109 ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans w450995
  have w756733 : S ^ 9 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans w903318
  obtain ⟨hr0, hr, w767044, hh⟩ := w979695 hS hc0
  have w522544 : 0 < S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have hn : ∀ J : Finset v642603, H (w886509 J) ≤ S ^ 2 → w225675 (w457746 w.W J) ≤ S := fun J w513829 => by
    have h := (w222774 (W := w.W) J).2
    nlinarith [w603083 (w457746 w.W J)]
  obtain ⟨a1, w350689, -, hv1⟩ := w254753 w hX' hS1 w522544 hδ1 w674471
  obtain ⟨a2, w158765, -, w291978⟩ := w254753 w w512847 hS1 w522544 hδ1 w523757
  obtain ⟨a3, w773225, -, w677075⟩ := w970986 w I hS1 w522544 hδ1 (hn I hI)
  obtain ⟨w560602, ha4, -, w085552⟩ := w970986 w I' hS1 w522544 hδ1 (hn I' hI')
  obtain ⟨hb1, w859850⟩ := w102883 w w350689 hr0 w767044 hv1 hθ
  obtain ⟨hb2, w526211⟩ := w102883 w w158765 hr0 w767044 w291978 hT
  obtain ⟨w924906, w863851⟩ := w102883 w w773225 hr0 w767044 w677075 hT
  obtain ⟨w604278, w223746⟩ := w102883 w ha4 hr0 w767044 w085552 hθ
  have hy : w.IsRat y₀ ((1 + 250 * 0) * S ^ 3) (B + 0 * (10 ^ 5 * w.w809109) * S ^ 4) :=
    hy₀.mono (by norm_num) (by norm_num)
  have m0 : ω.w953472 0 fun P => dist (w.v040221 P y₀) (w.v040221 P y₀) ≤ 0 :=
    v052466.w064037 ω fun P _ => by simp
  obtain ⟨c1, hc1, m1⟩ := v473531 w ω hω hS w234599 w756733 hB w817782 hΛ (by norm_num) hy (hb1.mono hr hh) m0 w859850
  obtain ⟨c2, w009678, w066881⟩ :=
    v473531 w ω hω hS w234599 w756733 hB w817782 hΛ (by norm_num) hc1 (hb2.mono hr hh) m1 w526211
  obtain ⟨w915672, hc3, w894543⟩ :=
    v473531 w ω hω hS w234599 w756733 hB w817782 hΛ (by norm_num) w009678 (w924906.mono hr hh) w066881 w863851
  obtain ⟨w905775, w148024, w258653⟩ :=
    v473531 w ω hω hS w234599 w756733 hB w817782 hΛ (by norm_num) hc3 (w604278.mono hr hh) w894543 w223746
  obtain ⟨f1, f2, w207706, w816711⟩ := w735426 hS w234599
  refine ⟨w905775, w148024.mono (by norm_num; linarith) (by norm_num; linarith), ?_⟩
  exact v052466.w953472.mono ω w258653 (by linarith) fun P _ h => h.trans (by linarith)

end w883580.Field.v690086
