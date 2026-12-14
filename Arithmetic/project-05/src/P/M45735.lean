import P.M23107
import P.M83636
import P.M03380

namespace w439130.w966260.v534810
open w439130.E.v692232 w439130.V.v748001 Loc Loc.w925180 Loc.v686540 Loc.w809669 w279396 w249689 w249689.w630761 w738162 w191466

section
variable {α : Type} [Primcodable α] {f g h : α → ℕ}

theorem w194920 (hf : Computable f) : Computable fun a => Nat.log 2 (f a) := by
  have pow : Primrec₂ fun (_ k : ℕ) => 2 ^ k :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp₂ (Primrec₂.const 2) Primrec₂.right
  refine ((Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp₂ pow Primrec₂.left)).to_comp.of_eq fun n => ?_).comp hf
  exact Nat.findGreatest_eq_iff.2 ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 fun e => h (by simp [e]),
    fun j hj _ => (Nat.lt_pow_of_log_lt one_lt_two hj).not_ge⟩

theorem w431778 (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable fun a => w474531 (f a) (g a) (h a) := by
  have key : ∀ G c k : ℕ, Nat.rec (motive := fun _ => ℕ) c (fun _ IH => 2 * c + (G + 1) * IH) k = w474531 G c k := by
    intro G c k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => 2 * c + (G + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => 2 * g q.1 + (f q.1 + 1) * q.2.2 :=
    w947723 (w040872 (w004186 2) (hg.comp Computable.fst))
      (w040872 (w947723 (hf.comp Computable.fst) (w004186 1)) (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec (h := fun a p => 2 * g a + (f a + 1) * p.2) hh hg step.to₂).of_eq fun _ => key _ _ _

end

theorem w274251 : Computable (w443803 w038215) ∧ Computable₂ (w978928 w038215) ∧ Computable w150123 ∧
    Computable w883049 ∧ Computable (w258818 w590049) := by
  have step : ∀ {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → Computable F' → (Computable F → P) → P :=
    fun e h k => k (h.of_eq fun g => (e g).symm)
  refine step (w583693.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w759303.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w978841.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w976135.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w828597.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w290142.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w321709.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w801273.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w615815.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w642404.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w084453.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w558588.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w885196.eq_1 w558588) ?_ fun _ => ?_
  rotate_left
  refine step (w599081.eq_1 w558588) ?_ fun _ => ?_
  rotate_left
  refine step (w351058.eq_1 w127720) ?_ fun _ => ?_
  rotate_left
  refine step (w385048.eq_1 w127720 w642404) ?_ fun _ => ?_
  rotate_left
  refine step (w705518.eq_1 w127720 (w885196 w558588) (w599081 w558588) w642404) ?_ fun _ => ?_
  rotate_left
  refine step (w815969.eq_1 w127720 (w885196 w558588) (w599081 w558588) w642404) ?_ fun _ => ?_
  rotate_left
  refine step (w884276.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w550668.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w443803.eq_1 w038215) ?_ fun _ => ?_
  rotate_left
  refine step (w942959.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w778976.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w150123.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w764206.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w155496.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w269308.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w156995.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w881093.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w087422.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (w253860.eq_1 w590049) ?_ fun _ => ?_
  rotate_left
  refine step (w194281.eq_1 w590049) ?_ fun _ => ?_
  rotate_left
  refine step (w234182.eq_1 w590049) ?_ fun _ => ?_
  rotate_left
  refine step (w258818.eq_1 w590049) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, Computable₂.mk ?_, ?_, ?_, ?_⟩
  all_goals
    try delta w978928 w443330 v258190 w042063 w248361 v088870 w553117 w771857 w450973 w692957 w500834
    try delta w883049 w273865 w281057 w911306 w475049 w492142 w047437.bound w708630 w611554
    repeat' first
      | with_reducible assumption
      | with_reducible exact w813507
      | with_reducible exact Computable.fst
      | with_reducible exact Computable.snd
      | with_reducible exact w004186 _
      | with_reducible apply w947723
      | with_reducible apply w040872
      | with_reducible apply v100079
      | with_reducible apply w970657
      | with_reducible apply w194920
      | with_reducible apply w431778
      | with_reducible apply w031071 w905403
      | with_reducible refine Computable.comp (by with_reducible assumption) ?_
      | delta w590049 w201277 w127720 w038215

theorem v383015 {size : ℕ → ℕ} {w668957 : ℕ → ℕ → ℕ} (hs : Computable size) (ht : Computable₂ w668957) :
    Computable₂ (w509768 size w668957) :=
  Computable₂.mk (w040872 (w947723 (ht.comp (hs.comp Computable.fst) Computable.snd) (w004186 1)) (hs.comp Computable.fst))

theorem w702566 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable (f ∘ g) := hf.comp hg

theorem v079563 {B : ℕ → ℕ} {size : ℕ → ℕ → ℕ} (hB : Computable B) (hs : Computable₂ size) :
    Computable₂ fun g m => (B (size g m) + 1) * size g m := Computable₂.mk (w040872 (w947723 (hB.comp hs) (w004186 1)) hs)

end w439130.w966260.v534810

namespace w439130.w966260
open v534810

def w237634 : ℕ → ℕ → ℕ := w475907 E.w858269 w590049 w883049

theorem w559509 (d n : ℕ) : w351061.w725609 d (1 / (n + 1)) (w237634 d n) := w435781 w675780 d n

theorem w942872 : Computable₂ w237634 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := w274251
  delta w237634 w475907 w713848 w970499
  exact w645218 (w702566 (w702566 (w702566 h₀ h₂) h₃) h₄)
    (v383015 h₄ (v383015 h₃ (v383015 h₂ (v079563
      (E.v798222.w475435.2 E.w497490.w780137 E.w933082 E.w497490.w956071 E.v798222.w475435.1) h₁))))

theorem w174434 : w351061.w253360 := ⟨w237634, w942872, w559509⟩

end w439130.w966260
