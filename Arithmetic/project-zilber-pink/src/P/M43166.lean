module
public import P.M95510
public import P.M00286
public import P.M08896
import P.M39198
import P.M45951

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

theorem w178017.w826831 (w : w178017 L) {ω : v052466} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → 𝓞 L} (ht : w.w733139 ω S n a V) {P : Nat.Primes}
    (hP : P ∈ ω.S) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    w225675 (w.v886128.v896483 P n (a P) E) ≤ S ^ 2 := by
  obtain ⟨-, hcard, htP⟩ := ht
  obtain ⟨hst, hb, hnl, -⟩ := htP P hP
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg _) hcard
  have h := w.v886128.w555798 P (ω.w899016 P hP) hst (ϱ := S.toNNReal)
    (fun α μ _ => by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]; exact hb α 0 μ) hE
  rw [Real.coe_toNNReal _ hS0] at h
  have w463900 : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have w728137 : (Fintype.card σ : ℝ) * n * Real.log P ≤ S * S := by
    rw [mul_assoc]; exact mul_le_mul hcard hnl w463900 hS0
  have hsq : Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ S := by
    calc Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ Real.sqrt (S * S) := Real.sqrt_le_sqrt w728137
      _ = S := Real.sqrt_mul_self hS0
  calc w225675 (w.v886128.v896483 P n (a P) E) ≤ S * Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) := h
    _ ≤ S * S := mul_le_mul_of_nonneg_left hsq hS0
    _ = S ^ 2 := by ring

theorem w178017.w135727 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → 𝓞 L} (ht : w.w733139 ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) {ν : ℝ} (hν : 1 ≤ ν) (w494274 : ν ≤ S ^ 2)
    (w254702 : ∀ P ∈ ω.S, ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), (w369767 fun o α => E α o) →
      w225675 (w.v886128.v896483 P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → w131897 → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.w098394 P n (4 * v918804 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ 3 / 2) (w112245 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (w337904 : ω.w953472 (S⁻¹ ^ 9) fun P => dist (w.v040221 P y) (w.v886128.v896483 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.w006080 ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have w828293 : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hc := w.w462912 hreg ht hy hν w494274 w254702 E hE hg (by linarith) w112245 w337904
  obtain ⟨y', f, hy', w029106, hsum, hd⟩ := hc
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) w112245
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, w029106, hsum, hd⟩
  have : e * (1 + 1 / S) ≤ 3 / 2 * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by norm_num)
  linarith

theorem w178017.w890109 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → w131897 → 𝓞 L} (ht : w.w733139 ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7)
    (E : (P : Nat.Primes) → σ → w131897 → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.w098394 P n (4 * v918804 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (w112245 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (w337904 : ω.w953472 (S⁻¹ ^ 9) fun P => dist (w.v040221 P y) (w.v886128.v896483 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.w463243 ω S n a V B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have w828293 : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hν : (1 : ℝ) ≤ S ^ 2 := by nlinarith
  have hc := w.w462912 hreg ht hy hν le_rfl (fun P hP E' w745764 => w.w826831 ht hP w745764) E hE hg he
    w112245 w337904
  obtain ⟨y', f, hy', w029106, hsum, hd⟩ := hc
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, w029106, hsum, hd⟩
  have hA := w725360 hS hν le_rfl
  have : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by linarith)
  nlinarith

end w883580.Field.v690086
