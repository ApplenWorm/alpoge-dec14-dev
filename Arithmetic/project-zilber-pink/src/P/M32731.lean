module
public import P.M44331
public import P.M28180
public import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w587673
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w999350.w405995 {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L')
    (hE : w369767 (v908891 E₁ E₂)) : w369767 (v908891 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact w352282.w374796 hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

end w883580.Cone.w587673
