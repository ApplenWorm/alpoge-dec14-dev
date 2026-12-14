module
public import P.M90789
public import P.M84783

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (w886607 : w911996 D)

theorem w266444 {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ≥0} (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    w025060 p (w883580.v036057 p f) (w883580.v036057 p f) ≤ B ^ 2 * Real.log p := by
  haveI := w883580.v589840.w548934 (p := p)
  have hle : ∀ μ, ((w883580.v036057 p f μ : ℝ≥0) : ℝ) ≤ B := fun μ =>
    (NNReal.coe_le_coe.2 (Set.indicator_le_self _ f μ)).trans (hf μ)
  unfold w025060
  calc ∫ μ, ((w883580.v036057 p f μ : ℝ) * (w883580.v036057 p f μ : ℝ)) ∂w099946 p ≤ ∫ _μ, B ^ 2 ∂w099946 p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
        rw [sq]
        exact mul_le_mul (hle μ) (hle μ) (NNReal.coe_nonneg _) hB
    _ = B ^ 2 * Real.log p := by
        rw [integral_const, smul_eq_mul, w883580.v589840.w955577, mul_comm]

theorem w843875 {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℝ → ℝ≥0} (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    v376252 p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold v376252
  calc ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (a i)) (w883580.v036057 p (a i))
      ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => w266444 hB (ha i)
    _ = n * (B ^ 2 * Real.log p) := by simp

theorem w710963 {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) {L : w131897 → ZMod (p ^ n)} (hL : w369767 L) :
    w225675 (w255659 w886607 n a L) ^ 2 ≤ 16 * M ^ 2 * (n * Real.log p) := by
  rw [← w206583, w789026 w886607 ha ha hL]
  calc v376252 p n a a ≤ n * ((4 * M) ^ 2 * Real.log p) := w843875 (by linarith) ha4
    _ = 16 * M ^ 2 * (n * Real.log p) := by ring

theorem w594362 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) {L : w131897 → ZMod (p ^ n)} (hL : w369767 L) :
    v050344 L (w255659 w886607 n a L) := by
  refine v050344.mono (w761562 w886607 ha le_rfl hL).1 ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem w669070 (hw : w356041) {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M)
    {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M)
    (w148024 : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) {L L' : w131897 → ZMod (p ^ n)} (hL : w369767 (v908891 L L')) :
    w225675 (w255659 w886607 n a L ⊞₂ w255659 w886607 n c L') ≤ 6 * M ^ 2 := by
  obtain ⟨hL₁, hL₂, hI⟩ := w250976.1 hL
  have w646646 : 0 ≤ M := by linarith
  have h0 : w530770 (w255659 w886607 n a L) (w255659 w886607 n c L') = 0 :=
    w145035 hI ((w005909 w886607 ha).w252960 L hL₁) (w594362 w886607 ha hL₁) (w594362 w886607 hc hL₂)
  have hx := w710963 w886607 w646646 ha ha4 hL₁
  have hy := w710963 w886607 w646646 hc w148024 hL₂
  have hb : 16 * M ^ 2 * (n * Real.log p) ≤ 16 * M ^ 2 * M := by gcongr
  have h3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h2 : w225675 (w255659 w886607 n a L ⊞₂ w255659 w886607 n c L') ^ 2 ≤ (6 * M ^ 2) ^ 2 := by
    rw [w909958, h0]
    nlinarith
  exact (pow_le_pow_iff_left₀ (w603083 _) (by positivity) two_ne_zero).1 h2

end w883580
