module
public import P.M98452
public import P.M52545
public import P.M48199

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w122069
open w357961 w357961.w080701 w903466 w883580 w883580.Field

theorem w745615 {G e d cl B₁ B₂ Λ : ℝ} (hG : 100 ≤ G) (he0 : 0 < e) (he1 : e ≤ 1 / 100) (w579870 : 0 ≤ d)
    (hd : d ≤ G) (w005232 : cl ≤ G) (hB₁ : B₁ ≤ 100 * G ^ 5 / e) (hB₂ : B₂ ≤ 100 * G ^ 5 / e)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) / (e ^ 2 / (8 * (6 * G)) * Λ) ≤ 1 / 10 := by
  set M := G / e with w357003
  have hM : 10 ^ 4 ≤ M := by rw [w357003, le_div_iff₀ he0]; nlinarith
  have w121071 : G = M * e := by rw [w357003, div_mul_cancel₀ _ he0.ne']
  have w646646 : 0 ≤ M := by linarith
  have w133042 : (10 : ℝ) ^ 8 ≤ M ^ 13 :=
    le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M) (by norm_num : 2 ≤ 13))
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have w736210 : 0 < G := by linarith
  have w687207 : G ^ 3 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hnum : B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e) ≤ 272 * G ^ 5 / e := by
    have h1 : cl * (6 * G) * (2 * (6 * G) / e) ≤ G * (6 * G) * (2 * (6 * G) / e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w005232 (by positivity)) (by positivity)
    have h2 : G * (6 * G) * (2 * (6 * G) / e) = 72 * (G ^ 3 / e) := by ring
    have h3 : G ^ 3 / e ≤ G ^ 5 / e := div_le_div_of_nonneg_right w687207 he0.le
    have h4 : 100 * G ^ 5 / e = 100 * (G ^ 5 / e) := by ring
    have h5 : 272 * G ^ 5 / e = 272 * (G ^ 5 / e) := by ring
    rw [h4] at hB₁ hB₂
    rw [h5]
    linarith
  have hdn : d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) ≤ 272 * G ^ 6 / e := by
    have h1 := mul_le_mul_of_nonneg_left hnum w579870
    have h2 : d * (272 * G ^ 5 / e) ≤ G * (272 * G ^ 5 / e) := mul_le_mul_of_nonneg_right hd (by positivity)
    have h3 : G * (272 * G ^ 5 / e) = 272 * G ^ 6 / e := by ring
    linarith
  have key : 130560 * G ^ 7 ≤ e ^ 3 * Λ := by
    have h1 : 130560 * G ^ 7 = (M ^ 7 * e ^ 3) * (130560 * e ^ 4) := by rw [w121071]; ring
    have w908112 : e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
    have h2 : (M ^ 7 * e ^ 3) * (130560 * e ^ 4) ≤ (M ^ 7 * e ^ 3) * M ^ 13 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : (M ^ 7 * e ^ 3) * M ^ 13 = e ^ 3 * M ^ 20 := by ring
    have h4 : e ^ 3 * M ^ 20 ≤ e ^ 3 * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    linarith
  have hpos : 0 < e ^ 2 / (8 * (6 * G)) * Λ := by positivity
  rw [div_le_iff₀ hpos]
  have hr : 272 * G ^ 6 / e ≤ 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) := by
    have hL : 272 * G ^ 6 / e = 130560 * G ^ 7 / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    have hR : 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) = e ^ 3 * Λ / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    rw [hL, hR]
    exact div_le_div_of_nonneg_right key (by positivity)
  linarith

theorem w243253 (w₀ : w883580.w178017) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (κ : ℝ≥0)
    {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) : w₀.v439092 P n (κ • a) E = κ • w₀.v439092 P n a E := by
  unfold w883580.w178017.v439092
  split_ifs with h7
  · rw [w883580.Cone.w524991 (w₀.sys P h7) ha κ hE, Core.w460046]
  · exact (w903466.v171606 κ).symm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w885302 (w : w883580.Field.v690086.w178017 L) (P : Nat.Primes) {n : ℕ} {a : w920300.w354910 L}
    (ha : ∀ τ, w849085 n (a τ)) (κ : ℝ≥0) (E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (hE : w369767 fun o i => E i o) :
    (w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P n ((κ • a) p.2) (E p)) =
      κ • w381257 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P n (a p.2) (E p) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [w883580.w024786]
  refine congrArg _ (funext fun p => ?_)
  exact w243253 w.v886128 P (ha p.2) κ (w644756 (q := fun _ => (P : ℕ) ^ n) hE p)

end w920300.v476373.w122069
