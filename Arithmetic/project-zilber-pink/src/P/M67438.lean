module
public import P.M28257
public import P.M14222

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w903466 w904492

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : w322504.{0} 𝔽}

theorem w975970 (hM : M.v296260 = 1) {h : M.F} {w492462 R₀ k : ℕ} (hk : 1 ≤ k) (hh : w327685 h w492462)
    (w181890 : w492462 ≤ k * R₀) : dist (w381057 (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  have hm : v296260 (M.Sub Unit) = 1 := by rw [w322504.w948958]; exact hM
  have w532320 : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))
  have w942730 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w406342 : (w492462 : ℝ) ≤ k * R₀ := by exact_mod_cast w181890
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w409173 : ((k : ℝ≥0)⁻¹ • h).v311397 ((R₀ + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0)⁻¹ • h := by
    apply w560912.ext
    funext a
    rw [w560912.w664324]
    have hs : ((k : ℝ≥0)⁻¹ • h).step a = h.step (a * k) := by
      rw [w560912.w927538 w532320]
      congr 1
      simp [div_eq_mul_inv]
    split_ifs with h1 h2
    · rw [hs]
      refine (top_le_iff.1 ?_).symm
      rw [← hh.2.1]
      apply h.anti
      have : a ≤ -((R₀ : ℝ) + 1) := by have w860464 := h1; push_cast at w860464; linarith
      nlinarith
    · rfl
    · rw [hs]
      refine (le_bot_iff.1 ?_).symm
      rw [← hh.2.2]
      apply h.anti
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push Not at h2'; push_cast at h2'; linarith
      nlinarith
  unfold w381057
  rw [w409173, dist_comm]
  refine (w560912.w756577 one_pos _).trans ?_
  rw [hm]
  simp

theorem w613835 (hM : M.v296260 = 1) {k : ℕ} (D : v999155 M k) {p p' : 𝔽 × 𝔽} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    w225675 (D.v565840.v892529 p).w219048 = w225675 (D.v565840.v892529 p').w219048 := by
  have hm : v296260 (M.Sub Unit) = 1 := by rw [w322504.w948958]; exact hM
  have h1 := w560912.w643623 hm (D.v565840.v892529 p)
  have h2 := w560912.w643623 hm (D.v565840.v892529 p')
  rw [D.v565840.w693819 hp, D.w818702 hp] at h1
  rw [D.v565840.w693819 hp', D.w818702 hp'] at h2
  exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 (h1.trans h2.symm)

theorem w646757 (hM : M.v296260 = 1) {k : ℕ} (D : v999155 M k) {p : 𝔽 × 𝔽} (hp : p ≠ 0) :
    w225675 (D.v565840.v892529 p).w219048 ≤ D.w492462 :=
  w983429 hM (D.w093978 hp)

theorem w421101 {k : ℕ} (D : v999155 M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.w492462 ≤ k * R₀ := by
  unfold v999155.w492462
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

end w883580.Field
