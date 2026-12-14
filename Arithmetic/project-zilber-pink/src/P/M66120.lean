module
public import P.M43883
public import P.M49789
public import P.M25480

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w705627
open w357961 w357961.w080701 w903466 v767560 w191077

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)

theorem w740408 {e f : w131897 → ZMod p} (he : w369767 (v908891 e f)) :
    ∃ B : w052702 p W.M, B.m = D.m ∧ ∀ γ (d : v954643 p), w485894 p γ → d ≠ 0 → w509259 p 2 d →
      B.F γ d = D.w173384 γ fun ω => ∑ α : Fin 2, d α * (![e, f] : Fin 2 → w131897 → ZMod p) α ω := by
  have hE : w369767 fun ω α => (![e, f] : Fin 2 → w131897 → ZMod p) α ω := w644385.2 he
  obtain ⟨w760178, w421561⟩ := w369767.w763413 hE
  obtain ⟨B, hm, hF, -⟩ := D.w361818 hE w421561
  exact ⟨B, hm, hF⟩

end w883580.Cone.w705627
