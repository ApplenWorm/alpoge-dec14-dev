module
public import P.M82896
public import P.M95510
import P.M72815
import P.M88502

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

namespace w826320

theorem w551011 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (w815056 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel w815056]

end w826320

open w826320

theorem w178017.w122382 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {k : ℕ}
    (hk : (k : ℝ) ≤ G) {σ : ℝ} (hσ : 1 ≤ σ) (w413779 : σ ≤ S) (π π' : Fin k → w142571 v642603)
    (hπ : ∀ v, (π v).v818032 ∧ (π' v).v818032) (hn : ∀ v, w225675 (w.W.F (π v)) ≤ σ ∧ w225675 (w.W.F (π' v)) ≤ σ)
    {u : w.W.M.F} {R B : ℝ} (hu : w.IsRat u R B) (hR : R ≤ S ^ 3) (hB : B ≤ G) :
    ∃ y : Fin k → w.W.M.F,
      (∀ v, w.IsRat (y v) (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4))
          (B + 2 * w.w809109 * (σ + 1) + 40 * w.w809109 * (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) + 1) *
            Real.log G) ∧
        w038385 (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3) (y v) u) ∧
      ω.w953472 (2 * k * G⁻¹ ^ 2) fun P => ∀ v,
        dist (w.v040221 P (y v)) ((w.v040221 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) ≤ 4 * G⁻¹ ^ 2 := by
  obtain ⟨⟨hS, w903318, w817782, hΛ⟩, hω, w450995⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have w234599 : w.w809109 ≤ S := by
    rcases le_or_gt w.w809109 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans w450995
  have hc0 : 0 ≤ w.w809109 := by linarith [w.w949725.hundred]
  have w417284 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) w903318
  have w736210 : (0 : ℝ) < G := by linarith
  have w688451 : G ≤ G ^ 2 := le_self_pow₀ w417284 (by norm_num)
  have w823810 : 0 ≤ Real.log G := Real.log_nonneg w417284
  have w702144 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have w732630 : (0 : ℝ) < σ := by linarith
  have w619423 : 10 ^ 7 * S ^ 6 ≤ G := (w551011 (C := 10 ^ 7) hS (k := 6) (m := 50) (by norm_num)
    (by norm_num)).trans w903318
  have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1
  have w578794 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
  have w224482 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have w383785 : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  have w962639 : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  set δ : ℝ := G⁻¹ ^ 2 with w930953
  have w522544 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (inv_nonneg.2 w736210.le) (inv_le_one_of_one_le₀ w417284)
  have w037486 : 1 / G ^ 2 ≤ δ := by rw [w930953, inv_pow, one_div]
  have w005050 : 100 ≤ G ^ 2 := by nlinarith [w619423, w688451]
  have w923552 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ w417284 (by norm_num)).trans hΛ
  set w046264 : ℝ := Real.log (σ * G ^ 2) with w068228
  have w102878 : Real.log (σ / δ) = w046264 := by rw [w930953, inv_pow, div_inv_eq_mul]
  have w174783 : 1 ≤ σ * G ^ 2 := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ w417284)
  have w262360 : 0 ≤ w046264 := Real.log_nonneg w174783
  have w147088 : w046264 ≤ 3 * S := by
    rw [w068228, Real.log_mul w732630.ne' (by positivity), Real.log_pow]
    have : Real.log σ ≤ Real.log S := Real.log_le_log w732630 w413779
    push_cast
    linarith
  set r : ℝ := 20 * σ * (1 + w046264) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrS : r ≤ 80 * S ^ 2 := by
    have hm : σ * (1 + w046264) ≤ S * (1 + 3 * S) := mul_le_mul w413779 (by linarith) (by linarith) hS0.le
    have he : r = 20 * (σ * (1 + w046264)) := by rw [hr]; ring
    have w681963 : S * (1 + 3 * S) = S + 3 * S ^ 2 := by ring
    linarith
  have w203211 : Real.log (G ^ 2) = 2 * Real.log G := by rw [Real.log_pow]; push_cast; ring
  choose p hp using fun v => w525120 w (hπ v).1 hσ w522544 hδ1 (hn v).1
  choose p' hp' using fun v => w525120 w (hπ v).2 hσ w522544 hδ1 (hn v).2
  simp only [w102878] at hp hp'
  have w889387 : R ≤ G ^ 2 := by linarith
  have w764960 : r ≤ G ^ 2 := by linarith
  have w489823 : B ≤ G ^ 2 := hB.trans w688451
  have w039680 : w.w809109 * (σ + 1) ≤ G := by
    have h1 : w.w809109 * (σ + 1) ≤ S * (σ + 1) := mul_le_mul_of_nonneg_right w234599 (by linarith)
    have h2 : S * (σ + 1) ≤ 2 * S ^ 2 := by nlinarith
    linarith
  have w247230 : w.w809109 * (σ + 1) ≤ G ^ 2 := w039680.trans w688451
  have w072567 : w.w809109 ≤ G ^ 2 := by linarith
  choose w₁ hw₁ using fun v =>
    w453803 w ω hω w005050 w072567 w037486 hδ1 w889387 w764960 w489823 w247230 w923552 hu (hp v).1
  have hR₁ : R + r + δ ≤ G ^ 2 := by linarith
  have hB₁ : B + w.w809109 * (σ + 1) + 10 * w.w809109 * (R + r + 1) * Real.log (G ^ 2) ≤ G ^ 2 := by
    rw [w203211]
    have w005232 : 0 ≤ w.w809109 * Real.log G := mul_nonneg hc0 w823810
    have h0 : w.w809109 * Real.log G ≤ S * S := mul_le_mul w234599 w817782 w823810 hS0.le
    have h1 : w.w809109 * Real.log G * (R + r + 1) ≤ w.w809109 * Real.log G * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_left (by linarith) w005232
    have w860464 : w.w809109 * Real.log G * (82 * S ^ 6) ≤ S * S * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_right h0 (by positivity)
    have h2 : 20 * (S * S * (82 * S ^ 6)) ≤ G := by
      have e : 20 * (S * S * (82 * S ^ 6)) = 1640 * S ^ 8 := by ring
      rw [e]
      exact (w551011 (C := 1640) hS (k := 8) (m := 50) (by norm_num) (by norm_num)).trans w903318
    have e : 10 * w.w809109 * (R + r + 1) * (2 * Real.log G) = 20 * (w.w809109 * Real.log G * (R + r + 1)) := by ring
    have w626430 : 3 * G ≤ G ^ 2 := by nlinarith
    linarith
  choose w₂ hw₂ using fun v =>
    w453803 w ω hω w005050 w072567 w037486 hδ1 hR₁ w764960 hB₁ w247230 w923552 (hw₁ v).1 (hp' v).1
  refine ⟨w₂, fun v => ⟨(hw₂ v).1.mono ?_ ?_, ((hw₂ v).2.2.1.trans (hw₁ v).2.2.1).mono ?_⟩, ?_⟩
  · linarith
  · rw [w203211]
    have e : B + 2 * w.w809109 * (σ + 1) + 40 * w.w809109 * (R + (40 * σ * (1 + w046264) + 4) + 1) * Real.log G -
        (B + w.w809109 * (σ + 1) + 10 * w.w809109 * (R + r + 1) * (2 * Real.log G) + w.w809109 * (σ + 1) +
          10 * w.w809109 * (R + r + δ + r + 1) * (2 * Real.log G)) =
          20 * (w.w809109 * Real.log G * (r + 8 - δ)) := by
      rw [hr]; ring
    have := mul_nonneg (mul_nonneg hc0 w823810) (show 0 ≤ r + 8 - δ by linarith)
    linarith
  · linarith
  · have w573381 : ∀ v, ω.w953472 (δ + δ) fun P =>
        (dist (w.v040221 P (w₂ v)) (w.v040221 P (w₁ v) ⊞₂ w.v040221 P (p' v)) ≤ δ ∧
          dist (w₁ v) (p' v) ≤ dist (w.v040221 P (w₁ v)) (w.v040221 P (p' v)) + δ) ∧
        (dist (w.v040221 P (w₁ v)) (w.v040221 P u ⊞₂ w.v040221 P (p v)) ≤ δ ∧
          dist u (p v) ≤ dist (w.v040221 P u) (w.v040221 P (p v)) + δ) :=
      fun v => v052466.w953472.v873474 ω (hw₂ v).2.2.2 (hw₁ v).2.2.2
    have w264725 := v052466.w600634 ω Finset.univ (fun _ => δ + δ) _ fun v _ => w573381 v
    refine v052466.w953472.mono ω w264725 ?_ fun P w572634 hQ v => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by rw [w930953]; ring)
    · obtain ⟨⟨h₂, -⟩, ⟨h₁, -⟩⟩ := hQ v (Finset.mem_univ v)
      have w140879 : P ∈ w.w467740 := hω (Finset.mem_coe.2 w572634)
      have hpP := (hp v).2.2 P w140879
      have w994765 := (hp' v).2.2 P w140879
      have hmid : dist (w.v040221 P u ⊞₂ w.v040221 P (p v)) (w.v040221 P u ⊞₂ (w.A.res P).F (π v)) ≤ δ := by
        have := w903466.w933315 (w.v040221 P u) (w.v040221 P (p v)) (w.v040221 P u) ((w.A.res P).F (π v))
        rw [dist_self, zero_add] at this
        exact this.trans hpP
      calc dist (w.v040221 P (w₂ v)) ((w.v040221 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v))
          ≤ dist (w.v040221 P (w₂ v)) (w.v040221 P (w₁ v) ⊞₂ w.v040221 P (p' v)) +
              dist (w.v040221 P (w₁ v) ⊞₂ w.v040221 P (p' v))
                ((w.v040221 P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.v040221 P (w₁ v)) (w.v040221 P u ⊞₂ (w.A.res P).F (π v)) +
              dist (w.v040221 P (p' v)) ((w.A.res P).F (π' v))) := add_le_add h₂ (w903466.w933315 _ _ _ _)
        _ ≤ δ + ((δ + δ) + δ) := by
            gcongr
            exact (dist_triangle _ _ _).trans (add_le_add h₁ hmid)
        _ = 4 * G⁻¹ ^ 2 := by rw [w930953]; ring

end w883580.Field.v690086
