module
public import P.M30483

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

def w183439 (ω : v052466) (Y : ℕ) (ζ : ℝ) : Prop :=
  ω.v820467 Y ζ ∧ w.w231743 ω ∧ ∃ (m₀ : ℕ) (H : 𝓞 L) (𝔞 : Ideal (𝓞 L)), 0 < m₀ ∧ (m₀ : ℝ) ≤ w.w809109 ∧
    Ideal.absNorm 𝔞 = Y ∧ (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ w.w809109 * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ w.w809109 * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)) ∧
    ∀ P ∈ ω.S, w.w293067 P 1 H ≠ 0 ∧ ∃ u : 𝓞 L,
      NumberField.house (u : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ∧
      w.w293067 P 1 (H + (m₀ : 𝓞 L) * u) = 0 ∧ w.w293067 P 2 (H + (m₀ : 𝓞 L) * u) ≠ 0

theorem w183439.mono {ω : v052466} {Y : ℕ} {ζ ζ' : ℝ} (hζ : ζ ≤ ζ') (h : w.w183439 ω Y ζ) :
    w.w183439 ω Y ζ' := by
  obtain ⟨hT, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, w246726, hP⟩ := h
  refine ⟨fun P w572634 => ⟨(hT P w572634).1, (hT P w572634).2.trans ?_⟩, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, w246726,
    fun P w572634 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨w713276, u, hu, h1, h2⟩ := hP P w572634
    exact ⟨w713276, u, hu.trans (mul_le_mul_of_nonneg_right hζ (Real.rpow_nonneg (Nat.cast_nonneg _) _)), h1, h2⟩

theorem w183439.v879284 {ω : v052466} {Y : ℕ} {ζ : ℝ} (h : w.w183439 ω Y ζ) : ω.v820467 Y ζ := h.1

theorem w183439.w131364 {ω : v052466} {Y : ℕ} {ζ : ℝ} (h : w.w183439 ω Y ζ) : w.w231743 ω := h.2.1

def w819806 (c : ℕ) (sc : w816080) (g : w566519) (T' : ℝ) : Prop :=
  w386538 c sc g T' ∧ w.w183439 sc.ω ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ w.w809109 ^ 10 ≤ T'

def w451918 (c : ℕ) (sc : w816080) (g : w566519) : Prop := w111917 c sc g ∧ w.w819806 c sc g sc.T

theorem w819806.w635123 {c c' : ℕ} {sc : w816080} {g : w566519} {T' : ℝ} (hW : w.w819806 c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : w.w819806 c' sc g T' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩, w875379, w916902⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have w813904 : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ w813904 hc
  have hinv : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  refine ⟨⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, w911673, fun P hP => ?_, w376869⟩, w183439.mono w hinv w875379, w916902⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  gcongr

end w178017

end w883580.Field.v690086
