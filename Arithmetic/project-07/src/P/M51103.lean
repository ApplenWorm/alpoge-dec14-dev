import P.M56113
import P.M83583
import P.M04335
import P.M18301
import P.M46960
import P.M09985
import P.M06321
import P.M35897
import P.M12838
import P.M80944

namespace w439130.w506851
open w439130.V.w618655 w439130.V.w214750 w387988 w387988.w897473 w387988.w233111

def w137089 (g : ℕ) : ℕ := ack 14 (g + 5)

def w237634 : ℕ → ℕ := w126701^[11] fun b => ack (4 * b + 21) (b + 5)

theorem w148650 : Computable w137089 :=
  computable₂_ack.comp (Computable.const 14) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem w355149 : w237634 = w126701 (w126701 w704379) := by
  have h : ∀ {α : Type} (f : α → α) x, f^[11] x = f (f (f^[9] x)) := fun _ _ => rfl
  rw [w237634, w704379, h]

theorem w942872 : Computable w237634 := by
  rw [w355149]
  exact w109543 _ (w109543 _ (w330367 w109543))

private theorem w003002 {α : Type} (f : α → α) (x : α) : f^[1] (f (f^[7] x)) = f^[9] x := by
  rw [Function.iterate_one, ← Function.iterate_succ_apply' f 7 x, ← Function.iterate_succ_apply' f 8 x]

private theorem w758480 (G : ℕ → ℕ) (hG : ∀ b, G b ≤ (ack 4)^[5] b) (b : ℕ) :
    w126701^[1] (w126701 (w126701^[7] G)) b ≤ (ack 13)^[5] b := by
  have w004267 := w069405 hG 9 b
  rw [show (4 + 9 : ℕ) = 13 from rfl] at w004267
  rw [w003002]
  exact w004267

private theorem w475067 : w593288 = w126701 (w126701^[7] (w347205 E.w858269 w949398)) := rfl

private theorem w057481 (b : ℕ) : w126701^[1] w593288 b ≤ (ack 13)^[5] b :=
  (Eq.le (congrArg (fun F : ℕ → ℕ => w126701^[1] F b) w475067)).trans
    (w758480 (w347205 E.w858269 w949398) w113907 b)

theorem w243749 : v383889 1 w593288 w137089 := by
  have hG : w767388 w593288 := by
    rw [w593288]
    exact w355839.w126701
  refine ⟨hG, fun b => ?_⟩
  have hA := w120644 13 5 b
  rw [show (13 + 1 : ℕ) = 14 from rfl, Nat.add_comm 5 b] at hA
  rw [w137089]
  exact (w057481 b).trans hA

theorem w599518 : w767388 w704379 := by
  have h : w767388 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((w355839.2 b).trans (w780623 b)).trans (ack_le_ack (by omega) le_rfl)⟩
  rw [w704379]
  exact h.w812168 9

theorem w623560 {G : ℕ → ℕ} (h : w767388 G) : v383889 1 G (w126701 G) := ⟨h, fun _ => le_rfl⟩

theorem w720684 : w607234 (w126701 w704379) :=
  (w837130 (w623560 w599518)).2 w373215.w904223.1

theorem w671944 : Integral.w602133 :=
  Integral.w194246 w493202 (w830669 w165410 v394382) (w836144 v394382)
    v394382

theorem w371324 : Integral.w194875 (w137089 0) := ((w671944 _ _ w243749).1 w536695).1

theorem w379803 : w054764.w233562 (w137089 0) :=
  w054764.w770708 w371324

theorem w968439 : Integral.w284652 w137089 :=
  ((w671944 _ _ w243749).1 w536695).2.1

theorem w314168 : Integral.w713787 w137089 := ((w671944 _ _ w243749).1 w536695).2.2

theorem w937001 : Integral.w118381 w137089 :=
  Integral.w289309 w493202 _ _ w243749.1
    (fun b => (w243749.1.w111181 (by norm_num) b).trans
      (by have h := w243749.2 b; rwa [Function.iterate_one] at h)) w536695

theorem w794164 : Integral.w089154 w237634 := by
  rw [w355149]
  exact (w671944 _ _ (w623560 w599518.w126701)).2.1 w720684

theorem w840855 : w500844 ∧ w283900 :=
  w562601 w165410 v394382 (w836144 v394382)

end w439130.w506851
