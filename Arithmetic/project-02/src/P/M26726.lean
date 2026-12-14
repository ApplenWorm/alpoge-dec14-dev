import P.M82316
import P.M33241
import P.M32220
import P.M18351

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w501599 : w946825 := by
  intro hP hG hK hD hB L Ω F _ _ _ _ _ _ b S V hb hV f a hf ha
  have k := hK L Ω F b S V hb hV
  have w794211 := hP L Ω b hb
  have g : ∀ i, w549286 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => (k.w290733 i f).1 (g i)
  obtain ⟨d, e, e1, ind, co, w545244, w609610⟩ := hB L Ω F b S V hb hV f hf
  have ne : ∀ q, w902116 b q = 1 → q ≠ 0 := fun q h h0 => by simp [(w794211.zero q).2 h0] at h
  obtain ⟨p, q, w087246, h⟩ := co (Fin d) fun j => a * e j
  have p1 := fun j l => ((h j).2 l).trans (w246239.2 fun i => hV.w585049 (ha i) (e1 i j))
  choose p' hp using fun j l => w794211.red _ (p1 j l)
  obtain ⟨q', hq⟩ := w794211.red q w087246.le
  have q0 : q' ≠ 0 := fun h0 => ((w794211.size _ _ hq).2.1 h0).ne w087246
  have tr := (gp S.pos.some).2.1
  obtain ⟨P₀, Q₀, u1, w780697⟩ := hD Ω Unit (fun _ => F) (fun _ => f) (fun _ => a) d (fun j _ => e j)
    (Matrix.of fun l j => p j l) q (fun _ => tr) (fun p h => ind p (h ())) (fun u => by
      obtain ⟨p, q, w087246, h⟩ := co Unit u
      exact ⟨p (), q, ne q w087246, fun _ => (h ()).1⟩) (ne q w087246) fun j _ => by rw [mul_assoc, (h j).1]; rfl
  obtain ⟨P, Q, d1, d2⟩ := hD L S.ι S.K (fun i => V.red i f) (fun i => V.red i a) d (fun j i => V.red i (e j))
    (Matrix.of fun l j => p' j l) q' (fun i => w904007 (f1 i).2) w545244 w609610 q0 fun j i => by
      have h1 : ∀ l, V.v i (aeval f (p j l)) ≤ 1 := fun l => ((gp i).1 _).trans_le (p1 j l)
      have := congrArg (V.red i) (h j).1
      rw [hV.w574632 _ _ _ (((gp i).1 q).trans w087246).le (hV.w585049 (ha i) (e1 i j)), hV.w574632 _ _ _ (ha i) (e1 i j),
        k.poly i f _ _ (f1 i).1 hq, k.sum _ _ _ _ fun l _ => hV.w585049 (h1 l) (e1 i l), ← mul_assoc] at this
      exact this.trans (Finset.sum_congr rfl fun l _ => by
        rw [hV.w574632 _ _ _ (h1 l) (e1 i l), k.poly i f _ _ (f1 i).1 (hp j l)]; rfl)
  have w857491 : ∀ n : ℕ, w781595 b (q ^ n) (q' ^ n) := fun n => by
    induction n with
    | zero => simpa using w794211.lift 1
    | succ n ih => rw [pow_succ, pow_succ]; exact w794211.w574632 _ _ _ _ ih hq
  refine ⟨_, _, _, _, P, Q, w794211.w019863 d (Matrix.of fun l j => p j l) _ fun l j => hp j l, w857491 d, pow_ne_zero _ q0, ?_,
    d1, d2⟩
  simp only [Finset.univ_unique, Finset.prod_singleton] at u1
  refine mul_right_cancel₀ (b := aeval f (Q₀ default)) (fun h0 => tr ⟨_, (w780697 _).1, h0⟩) ?_
  rw [← map_mul, u1, map_mul, ← (w780697 _).2]
  ring

end w439130.w902588.w984841
