module
public import P.M77087
public import P.M90789
public import P.M52599
public import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w228168 {γ : ℝ → ℝ≥0} (w418518 : Measurable γ) (w341837 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    w849085 1 (w710744 γ) := by
  obtain ⟨B, hB⟩ := w341837
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases h : m = 0
    · simp [w710744, h, w418518]
    · simp only [w710744, h, if_false]
      exact measurable_const
  · by_cases h : m = 0
    · simp [w710744, h, hB μ]
    · simp [w710744, h]
  · by_cases h : m = 0
    · simp [w710744, h]
    · simp [w710744, h]
  · have : m ≠ 0 := by omega
    simp [w710744, this]

theorem w178017.w782223 (w : w178017) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {γ : ℝ → ℝ≥0}
    (w418518 : Measurable γ) (w341837 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {E : w131897 → ZMod ((P : ℕ) ^ 1)} (hE : w369767 E) :
    w.v439092 P 1 (w710744 γ) E = w.w173384 P γ (w117678 (P : ℕ) 0 ∘ E) := by
  unfold w178017.v439092 w178017.w173384
  rw [dif_pos hP, Cone.w032073 (w.sys P hP) (w228168 w418518 w341837) (by simp [w710744]) le_rfl hE]
  simp [w710744]

theorem w178017.w343307 (w : w178017) (P : Nat.Primes) (n : ℕ) (a : Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit → w131897 → ZMod ((P : ℕ) ^ n)) : w.v896483 P n a E = w.v439092 P n (a ()) (E ()) := by
  unfold w178017.v896483
  rw [Finset.univ_unique]
  exact w068635 _ _

theorem w178017.w856610 (w : w178017) (P : Nat.Primes) (n : ℕ) (a : Unit ⊕ Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit ⊕ Unit → w131897 → ZMod ((P : ℕ) ^ n)) :
    w.v896483 P n a E = w.v439092 P n (a (.inl ())) (E (.inl ())) ⊞₂ w.v439092 P n (a (.inr ())) (E (.inr ())) := by
  unfold w178017.v896483
  have hu : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by decide
  rw [hu]
  exact w352282.w853008 (by simp) _

end w883580
