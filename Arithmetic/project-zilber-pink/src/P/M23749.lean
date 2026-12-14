module
public import P.M43166
import P.M51302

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
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w178017.w463243.v311397 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → 𝓞 L} (ht : w.w733139 ω S n a V) {B e : ℝ}
    (he : e ≤ 3 / 2) (h : w.w463243 ω S n a V B e) {ν : ℝ} (hν : 1 ≤ ν) (w494274 : ν ≤ S ^ 2)
    (w254702 : ∀ P ∈ ω.S, ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), (w369767 fun o α => E α o) →
      w225675 (w.v886128.v896483 P n (a P) E) ≤ ν) :
    w.w006080 ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, w029106, hfe, hf⟩ := h
  have ht' := ht
  unfold w178017.w733139 at ht'
  classical
  let E : (P : Nat.Primes) → σ → w131897 → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then ((ht'.2.2 P hP).2.2.2).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.w098394 P n (v918804 S) (E P) V := by
    intro P hP
    have w203611 : E P = ((ht'.2.2 P hP).2.2.2).choose := dif_pos hP
    rw [w203611]
    exact ((ht'.2.2 P hP).2.2.2).choose_spec
  have w240723 : 0 ≤ v918804 S := by unfold v918804; positivity
  have w370334 : ∀ P ∈ ω.S, w.w098394 P n (4 * v918804 S) (E P) V := by
    intro P hP
    obtain ⟨hu, hpr⟩ := hE P hP
    exact And.intro hu fun α => (hpr α).trans (by linarith)
  have hR : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine w.w135727 hreg ht hy hR hν w494274 w254702 E w370334 w029106 he hfe ?_
  have hQ : ∀ P ∈ ω.S, dist (w.v040221 P y) (w.v886128.v896483 P n (a P) (E P)) ≤ f P + S⁻¹ ^ 2 := by
    intro P hP
    have h1 := hf P hP (E P) (hE P hP)
    have h2 : 0 ≤ S⁻¹ ^ 2 := by positivity
    linarith
  exact v052466.w953472.mono _ (v052466.w064037 _ hQ) (pow_nonneg (inv_nonneg.mpr hS0) 9)
    fun _ _ hP => hP

end w883580.Field.v690086
