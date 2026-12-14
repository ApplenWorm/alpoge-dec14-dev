module

public import P.M06661

@[expose] public section

noncomputable section

namespace w920300.v468098.v426013

open w883580

theorem w924820 {ce c c' : ℕ} {B x : ℝ} {sc : w816080} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : w665743.w864537 ce c' B x sc h) : w665743.w864537 ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.w935568
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.w712866
  have w646872 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.w487912, hs.w804391, hs.w669941, (pow_le_pow_right₀ hT hc).trans hs.w712866,
    (pow_le_pow_right₀ w646872 hc).trans hs.w406919, (pow_le_pow_right₀ w646872 hc).trans hs.w659948, hs.w537392, ?_, hs.w272391,
    hs.w771002, (pow_le_pow_right₀ w646872 hc).trans hs.w919198, (pow_le_pow_right₀ hG hc).trans hs.w445622, hs.w314360, hs.w849148⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end w920300.v468098.v426013
