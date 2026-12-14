module

public import P.M58295

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431.w519568

open w357961

theorem w144280 {T : v556251} {x : ℕ → T.tow738040.X} {x₀ : T.tow738040.X}
    (hx : Tendsto x atTop (𝓝 x₀)) {φ : ℝ} (hb : ∀ k, T.v992012 (x k).pt.1 φ) :
    T.v992012 x₀.pt.1 φ := by
  have hd : Tendsto (fun k => ENNReal.ofReal (dist (x k) x₀)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hx)
  have hrel : ∀ k, T.rel (x k).pt.1 x₀.pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) ∧
      T.rel x₀.pt.1 (x k).pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) := fun k =>
    ⟨(ENNReal.le_ofReal_iff_toReal_le (w738040.w306537 (x k).pt x₀.pt) dist_nonneg).mpr
        (v556251.w075919 (x k) x₀),
      (ENNReal.le_ofReal_iff_toReal_le (w738040.w306537 x₀.pt (x k).pt) dist_nonneg).mpr
        (by rw [dist_comm]; exact v556251.w075919 x₀ (x k))⟩
  constructor
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel (T.w857491 φ T.o) x₀.pt.1
        ≤ T.rel (T.w857491 φ T.o) (x k).pt.1 + T.rel (x k).pt.1 x₀.pt.1 :=
          w924590.w668624 _ _ _ _
      _ = T.rel (x k).pt.1 x₀.pt.1 := by rw [T.w644840 (hb k).1, zero_add]
      _ ≤ _ := (hrel k).1
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel x₀.pt.1 (T.w857491 (-φ) T.o)
        ≤ T.rel x₀.pt.1 (x k).pt.1 + T.rel (x k).pt.1 (T.w857491 (-φ) T.o) :=
          w924590.w668624 _ _ _ _
      _ = T.rel x₀.pt.1 (x k).pt.1 := by rw [T.w644840 (hb k).2, add_zero]
      _ ≤ _ := (hrel k).2

end w920300.w196431.w519568
