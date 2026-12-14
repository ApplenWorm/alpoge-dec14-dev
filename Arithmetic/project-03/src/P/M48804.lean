import P.M40937
import P.M28860
import P.M33243

namespace w439130.V.v817492
open w439130.V.w618655 w439130.V.w618655.w798481

theorem w991492 (w727006 : w575420) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : v538031 a i b ≤ v538031 a j b :=
  ((w727006 a).2.2 _ (w727006 a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem w834719 (s : One.w018983) (span : v748001.w800262) (bounded : w450958) (w727006 : w575420)
    (aux : w636801) (w951026 : w694892) (tensor : w579700)
    (point : ∀ a, w855058 (v538031 a 4) (w878190 a)) (formula : ∀ a, w855058 (v538031 a 7) (w517102 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : w203833 a (v538031 a i) :=
  One.w074226 s span bounded w727006 aux w951026 tensor (point a _ (w991492 w727006 a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (w991492 w727006 a hi)

structure w253201 : Prop where
  w683356 : w426908 w044721
  w166170 : w426908 w821595
  quot : w440502
  gradient : w328407
  w382262 : w023602
  w927919 : w402861
  point : w312769
  w483221 : w932927
  field : w067423
  dual : w237592
  w342749 : w820996

theorem w966119 (s : w534413) (t : w253201) (zeros : v734797.v715517) (dual : w866641)
    (ext : w850248.w469660) (sum : w874488.w739761) (count : w874488.w919304)
    (frames : w724852) : w216395 ∧ w950978 :=
  ⟨t.w342749 dual ext _ _ (t.dual s.w727006 sum count t.w166170 s.kernel s.parameters t.point t.w483221 t.field t.quot frames),
    t.w927919 s.w727006 t.w683356 t.quot t.gradient (t.w382262 zeros) frames⟩

end w439130.V.v817492
