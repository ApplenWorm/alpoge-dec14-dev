module

public import P.M50951

@[expose] public section

noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R}

theorem w347271 {x x' : M.F} (h : w560912.w880964 x x') {a : ℝ} (ha : x.v008408 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) :=
  h.v538817 ha
end w322504
end w357961
