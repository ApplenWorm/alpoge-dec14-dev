module
public import P.M55717

@[expose] public section

noncomputable section
namespace w439130.w843312.w448691

namespace w617917

theorem v812981 {W : Type} [Fintype W] (wt h μ ν r : W → ℝ) (n η : ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (hle : ∀ w, h w ≤ n * μ w + η * n * ν w + r w) :
    ∑ w, wt w * h w ≤
      n * ∑ w, wt w * μ w + η * n * ∑ w, wt w * ν w + ∑ w, wt w * r w := by
  calc ∑ w, wt w * h w ≤ ∑ w, wt w * (n * μ w + η * n * ν w + r w) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (hwt w)
    _ = ∑ w, (n * (wt w * μ w) + η * n * (wt w * ν w) + wt w * r w) :=
        Finset.sum_congr rfl fun w _ => by ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end w617917

theorem w577347 : w617917 := by
  intro W _ wt h μ ν r n η hn hwt hh hle
  have key := w617917.v812981 wt h μ ν r n η hwt hle
  rw [hh] at key
  have w157548 : -(η * ∑ w, wt w * ν w) - (∑ w, wt w * r w) / n =
      (-(η * n * ∑ w, wt w * ν w) - ∑ w, wt w * r w) / n := by
    field_simp
  rw [w157548, div_le_iff₀ hn]
  linarith

end w439130.w843312.w448691
