import P.M15573
import P.M38593
import P.M46655
import P.M78198
import P.M15212
import P.M50865
import P.M14975
import P.M88414

namespace w439130.w197636
open w439130.V w439130.w534333 w439130.w777336

theorem w159229 {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (h : w056610.w375652 (fun _ P m f => ∀ i, w287141 P m 0 (f i)) A e err) :
    w616480 (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6) :=
  w795726 w874488.w226195 w874488.w392156 w874488.w447368
    (w196056 v480369.charpoly) (fun _ _ => w684304) A e err h

theorem w043712 : w316230 := by
  have lang := w803835
  unfold w579327 w534333.w625251 at lang
  have h := w159229 lang
  beta_reduce at h
  exact h

theorem w167665 : w690470 := w661029 v480369.w683356 _ _ w121505.w546222

end w439130.w197636
