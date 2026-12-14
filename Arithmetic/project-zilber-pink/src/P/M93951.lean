module
public import P.M28257

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w903466 w904492

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : w322504.{0} 𝔽}

theorem w482282 {k : ℕ} (D : v999155 M k) {a : ℝ} (ha : a ≤ -(D.w492462 : ℝ)) : D.v565840.step a = w657597.const ⊤ := by
  show D.w629235 (D.v498322 a) = w657597.const ⊤
  have hc : ⌈a⌉ ≤ -(D.w492462 : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.w492462 < D.v498322 a := by unfold v999155.v498322; omega
  apply w657597.ext
  funext e'
  rw [w657597.w951173]
  exact D.w421981 hi e'

theorem w993636 {k : ℕ} (D : v999155 M k) {a : ℝ} (ha : (D.w492462 : ℝ) < a) : D.v565840.step a = w657597.const ⊥ := by
  show D.w629235 (D.v498322 a) = w657597.const ⊥
  have hc : (D.w492462 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.v498322 a = 0 := by unfold v999155.v498322; omega
  rw [hi]
  apply w657597.ext
  funext e'
  rw [w657597.w068711]
  exact D.w561718 e'

theorem w408682 (hM : M.v296260 = 1) (𝔟 : w657597 M) : 𝔟.v857391 ≤ 1 := by
  rw [← 𝔟.w453610 (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc _ ≤ w322504.w553964 (⊤ : M.Sub Unit) := w322504.w367611.monotone le_top
    _ = 1 := by rw [w322504.w038050, hM]; simp

end w883580.Field
