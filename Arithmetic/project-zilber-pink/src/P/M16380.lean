module
public import P.M50631

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open Fintype (card)
noncomputable section

lemma w618889 {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : w654877) : w225675 D' w ≤ w225675 D w := by
  unfold w225675
  refine Finset.sum_le_sum fun e _ => ?_
  have hD : (0 : ℝ) < D := by exact_mod_cast h0
  have w065424 : (D : ℝ) ≤ D' := by exact_mod_cast h
  dsimp only
  gcongr
  · norm_num
lemma w279396.v034485 {D D' i : ℕ} {p : w049791} {I : Prop} {g : w599270 → w654877} (H : w279396 D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    w279396 D' i p I g :=
  ⟨H.f670928, H.sum, H.small, H.pole, H.div, fun s => (w618889 h0 h _).trans (H.norm s)⟩

end
end w357961.v810778
