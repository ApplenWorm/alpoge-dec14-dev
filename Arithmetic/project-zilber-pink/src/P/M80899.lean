module
public import P.M48605
import P.M50916
import P.M02538

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

theorem v359527.v349236.w826864 {Z : v359527} (P : Nat.Primes) (D : Z.v349236 P) :
    Nonempty (v760493 Z.w554418 D.w546284 (w637941 P)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r⟩ := D.w683437
  exact r.v230108

end w357961
