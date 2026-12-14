module
public import P.M77087
public import P.M70405

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w178017.w002123 (w : w178017) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (w743437 : w357961.w560388.v383305 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ≥0}
    (hγ : w485894 (P : ℕ) γ) (w056674 : w485894 (P : ℕ) (v036057 (P : ℕ) γ)) {e : w131897 → ZMod (P : ℕ)} (he : w369767 e) :
    l.toNNReal • w.w173384 P (fun μ => v036057 (P : ℕ) γ μ / l.toNNReal) e = w.w558781 P γ e := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hl' : l.toNNReal ≠ 0 := by simpa using hl
  have hcc : v036057 (P : ℕ) (fun μ => v036057 (P : ℕ) γ μ / l.toNNReal) = (l.toNNReal)⁻¹ • v036057 (P : ℕ) γ := by
    funext μ
    unfold v036057
    by_cases h : μ ∈ w357961.w560388.v383305 (P : ℕ)
    · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
    · simp only [Set.indicator_of_notMem h, Pi.smul_apply, smul_eq_mul, mul_zero]
  unfold w178017.w173384 w178017.w558781
  rw [hcc, (w.digits P).smul w056674 he, (w.core P).w460046, smul_smul, mul_inv_cancel₀ hl', one_smul,
    v873289.w558472 (w.digits P) (by omega) w743437 hγ w056674 he]

end w883580
