module

public import P.M48366

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580

structure w579524 (c : ℕ) (Θ : ℝ) (sc : w816080) (h η : ℝ) (M : ℕ) : Prop where
  w350050 : w648824.w841544 sc
  w174030 : sc.e ≤ (sc.T ^ c)⁻¹
  w669941 : h⁻¹ ≤ sc.τ
  w406919 : (h * sc.T) ^ c ≤ sc.lo
  w659948 : (h * sc.T) ^ c ≤ sc.ω.Λ
  w537392 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.v820467 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  w272391 : sc.Y ≤ 2 * sc.lo
  w919198 : (h * sc.T) ^ c ≤ sc.G
  w412723 : Θ ^ c ≤ sc.T
  w935568 : sc.T ^ c ≤ h
  w219237 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  w890138 : 0 < η
  w551512 : η ≤ Θ ^ (-(c : ℝ))
  w943696 : Real.log sc.T ≤ Θ
  w767261 : Real.log sc.Y ≤ Θ
  w848283 : sc.n * Real.log sc.Y ≤ Θ
  w835297 : sc.T ^ (-(1 / 2 : ℝ)) ≤ η
  w694232 : sc.G ^ c ≤ sc.ω.Λ

end w920300.w502244
