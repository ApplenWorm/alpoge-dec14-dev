import P.M47634
import P.M99130

section

noncomputable section
open NumberField Module w702762

namespace w403962.w179356.w915357

theorem w864548 : w013724 := by
  intro C hC d l g hl K _ _ hd
  classical
  have hm : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hbound := hC d l g hl K {c : ClassGroup (𝓞 K) // c ^ l = 1} (discr K).natAbs
    (fun c => algebraMap (𝓞 K) K (w290609.v555161.w045889.gen l c)) hd hm
    (fun p _ h => by simpa using Int.natAbs_dvd_natAbs.mpr h)
    (fun c => ⟨by simpa using w290609.v555161.w045889.w669664 l c,
        w290609.v555161.w045889.w618632 _ l c⟩)
    (fun i j h => w290609.v555161.w045889.w609011 l hl i j h)
  have habs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.card_eq_fintype_card, ← habs]
  exact hbound

end w403962.w179356.w915357
