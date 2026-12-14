import P.M25581
import P.M88908
import P.M34694
import P.M50171
import P.M71891
import P.M57946

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
set_option linter.unusedSectionVars false in
theorem _root_.w439130.w181769.w441047 (C₁ : ℝ) (a : ℕ) :
    w439130.w181769.w018435 d n C₀ C₁ 0 a 0 := by
  filter_upwards [w439130.w181769.w705811,
    w439130.w181769.w028810 0 (w439130.w181769.w056155 (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.v665726 hA).mono (by linarith) (by simp),
      w953472.v586705 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.w006941 E hE.1, w379801.w272226]
  exact ((w194888 p.1 0).2.trans w986523).trans_le (pos a).le
end w357961.w080701
