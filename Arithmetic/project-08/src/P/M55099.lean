module

public import P.M50951

@[expose] public section

noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R}

theorem w347271 {x x' : M.F} (h : w560912.w880964 x x') {a : ℝ} (ha : x.v008408 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := v420153 h a ha
  rw [← h₁, ← h₂]
  exact v747052.Sub.w551292 he

end w322504
end w357961
