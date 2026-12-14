module
public import P.M92805

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743
open w883580

structure w864537 (ce c : ℕ) (B x : ℝ) (sc : w816080) (h : ℝ) : Prop where
  w487912 : x ^ c ≤ sc.T
  w804391 : sc.n ≤ ⌈x⌉₊
  w669941 : h⁻¹ ≤ sc.τ
  w712866 : sc.T ^ c ≤ h
  w406919 : (h * sc.T) ^ c ≤ sc.lo
  w659948 : (h * sc.T) ^ c ≤ sc.ω.Λ
  w537392 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.v820467 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  w272391 : sc.Y ≤ 2 * sc.lo
  w771002 : Real.log sc.Y ≤ B * Real.log x
  w919198 : (h * sc.T) ^ c ≤ sc.G
  w445622 : sc.G ^ c ≤ sc.ω.Λ
  w314360 : sc.e = (sc.T ^ ce)⁻¹
  w849148 : sc.T * h⁻¹ ≤ sc.τ

end w920300.w665743
