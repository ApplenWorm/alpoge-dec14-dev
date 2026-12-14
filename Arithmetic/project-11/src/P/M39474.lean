import P.M55621
import P.M73091
import P.M82343
import P.M81011
import P.M26075
import P.M93555

namespace w403962.w820376.w057328
open w439130 w439130.V w439130.V.w618655

theorem w991492 (w727006 : w575420) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : v538031 a i b ≤
    v538031 a j b :=
  ((w727006 a).2.2 _ (w727006 a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem w834719 (s : w820376.w552837.w018983) (span : w494645.w923000)
    (bounded : w450958) (w727006 : w575420)
    (aux : w636801) (w951026 : w694892) (tensor : w579700)
    (point : ∀ a, w855058 (v538031 a 4) (w878190 a))
    (formula : ∀ a, w855058 (v538031 a 7) (w517102 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : w203833 a (v538031 a i) :=
  w820376.w552837.w074226 s span bounded w727006 aux w951026 tensor
      (point a _ (w991492 w727006 a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (w991492 w727006 a hi)

end w403962.w820376.w057328
