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

theorem w958975 {B : ℕ → ℕ} {m : ℕ} (hB : B = fun g => ack m (g + 5)) : Computable B := by
  subst hB
  exact computable₂_ack.comp (Computable.const m) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem w398371 {α : Type} (f : α → α) {x y z : α} (hz : z = f^[11] x) (hy : y = f^[9] x) : z = f (f y) := by
  subst hz hy
  rfl

theorem w926640 {G B : ℕ → ℕ} (hB : B = w126701 (w126701 G)) (h : Computable G) : Computable B := by
  subst hB
  exact w109543 _ (w109543 _ h)

theorem w427833 {G V V' F B : ℕ → ℕ} {k m : ℕ} (small : ∀ b, G b ≤ (ack 4)^[5] b) (hF : F = w126701 V) (hV : V = V')
    (hV' : V' = w126701^[7] G) (good : w767388 V) (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    v383889 k F B := by
  subst hF hV hV' hm hB
  refine ⟨good.w126701, fun b => ?_⟩
  rw [← Function.iterate_succ_apply' w126701 7, ← Function.iterate_add_apply]
  exact ((w069405 small (k + 8) b).trans (w120644 _ 5 b)).trans_eq (congrArg (ack _) (Nat.add_comm 5 b))

theorem w021266 : w593288 = w126701 w832602.w048771 := Eq.refl w593288

theorem w511937 : w832602.w048771 = w235124 E.w858269 w949398 := Eq.refl w832602.w048771

theorem w038701 : w235124 = fun B s => w126701^[7] (w347205 B s) := Eq.refl w235124

theorem w251423 : w704379 = w126701^[9] fun b => ack (4 * b + 21) (b + 5) := Eq.refl w704379

theorem w067410 {B : ℕ → ℕ} {k m : ℕ} (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    v383889 k w593288 B :=
  w427833 w113907 w021266 w511937 (congrFun (congrFun w038701 _) _) w355839 hB hm

theorem w854452 {V V' B : ℕ → ℕ} (hB : B = w126701^[9] fun b => ack (4 * b + 21) (b + 5)) (good : w767388 V)
    (hV : V = V') (le : ∀ g, V' g ≤ ack 12 (g + 5)) : w767388 B := by
  subst hV
  have h : w767388 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((good.2 b).trans (le b)).trans (ack_le_ack (by omega) le_rfl)⟩
  generalize (fun b => ack (4 * b + 21) (b + 5)) = D at hB h
  subst hB
  exact h.w812168 9

theorem w623560 {G : ℕ → ℕ} (h : w767388 G) : v383889 1 G (w126701 G) := ⟨h, fun _ => by rw [Function.iterate_one]⟩

theorem w174890 : w137089 = fun g => ack 14 (g + 5) := Eq.refl w137089

theorem w485956 : w237634 = w126701^[11] fun b => ack (4 * b + 21) (b + 5) := Eq.refl w237634

theorem w148650 : Computable w137089 := w958975 w174890

theorem w355149 : w237634 = w126701 (w126701 w704379) := w398371 w126701 w485956 w251423

theorem w942872 : Computable w237634 :=
  w926640 w355149 (w330367 w109543)

theorem w243749 : v383889 1 w593288 w137089 := w067410 w174890 (by norm_num)

theorem w599518 : w767388 w704379 :=
  w854452 w251423 w355839 w511937 w780623

theorem w746708 {G : ℕ → ℕ} (h : w767388 G) (all : w236774 G) : w607234 (w126701 G) :=
  (w837130 (w623560 h)).2 all.1

theorem w720684 : w607234 (w126701 w704379) := w746708 w599518 w373215.w904223

theorem w671944 : Integral.w602133 :=
  Integral.w194246 w493202 (w830669 w165410 v394382) (w836144 v394382)
    v394382

structure w320185 (B : ℕ → ℕ) : Prop where
  int : Integral.w194875 (B 0)
  w822533 : Integral.w284652 B
  w314168 : Integral.w713787 B
  field : Integral.w118381 B

theorem w520851 {G B : ℕ → ℕ} (h : v383889 1 G B) (fibre : w054166 G) : w320185 B := by
  obtain ⟨a, b, c⟩ := (w671944 _ _ h).1 fibre
  refine ⟨a, b, c, Integral.w289309 w493202 _ _ h.1 (fun n => ?_) fibre⟩
  have := h.2 n
  rw [Function.iterate_one] at this
  exact (h.1.w111181 (by norm_num) n).trans this

theorem v925712 : w320185 w137089 := w520851 w243749 w536695

theorem w371324 : Integral.w194875 (w137089 0) := v925712.int

theorem w379803 : w054764.w233562 (w137089 0) :=
  w054764.w770708 w371324

theorem w968439 : Integral.w284652 w137089 := v925712.w822533

theorem w314168 : Integral.w713787 w137089 := v925712.w314168

theorem w937001 : Integral.w118381 w137089 := v925712.field

theorem w825800 {G B : ℕ → ℕ} (hB : B = w126701 (w126701 G)) (h : w767388 G) (fibre : w607234 (w126701 G)) :
    Integral.w089154 B := by
  subst hB
  exact (w671944 _ _ (w623560 h.w126701)).2.1 fibre

theorem w794164 : Integral.w089154 w237634 :=
  w825800 w355149 w599518 w720684

theorem w840855 : w500844 ∧ w283900 :=
  w562601 w165410 v394382 (w836144 v394382)

end w439130.w506851
