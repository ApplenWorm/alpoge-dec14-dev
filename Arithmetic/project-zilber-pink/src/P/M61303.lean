module

public import P.M33708

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w647763
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section w924222
variable (F : v412880 P) (y : V → P) (q p : P)

theorem w132382 :
    F.val (w156992 T y) ≤ F.val (w156992 (w128327 T u c) (w935739 (y u) y)) := by
  have e : w935739 (y u) y = y ∘ fun o => o.getD u := by funext o; cases o <;> rfl
  rw [e]
  exact F.w493881 _ T _ (fun _ _ => 1) (fun _ x => (x, c x)) (fun z => by simp [w128327]) y

theorem w292087 :
    F.val (w156992 (v224196 T u c) (w166104 q p y)) ≤ F.val (w156992 (v224196 T u c) (w166104 p q y)) := by
  have e :
      w166104 p q y = w166104 q p y ∘ fun o => o.elim (some none) (·.elim none (some ∘ some)) := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e]
  exact F.w493881 _ _ _ (fun _ _ => 1) (fun _ x => x) (fun z => by
    simp only [v224196, prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem w034060 :
    F.val (w156992 (v224196 T u c) (w166104 (y u) p y)) ≤ F.val (w156992 (w128327 T u c) (w935739 p y)) := by
  have e : w166104 (y u) p y = w935739 p y ∘ fun o => o.elim (some u) id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.w493881 id _ _ (fun o w => if o = some u ∧ c (w (some (some u))).1 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single (some u) (fun o h => by simp [h])]
  simp only [push, v224196, w128327, id]
  split_ifs <;> simp_all

theorem w150194 :
    F.val (w156992 (v224196 T u c) (w166104 p p y)) ≤ F.val (w156992 (w128327 T u c) (w935739 p y)) := by
  have e : w166104 p p y = w935739 p y ∘ fun o => o.elim none id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.w493881 id _ _ (fun o w => if o = none ∧ (w (some none)).2 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single none (fun o h => by simp [h])]
  simp only [push, v224196, w128327, id]
  split_ifs <;> simp_all
end w924222

variable (F : Flat)

theorem w150191 {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W]
    [∀ o, Fintype (Y o)] (S : (∀ o, Y o) → ℚ) (y : W → v297605) :
    ConvexOn ℝ Set.univ fun q => F.val (w156992 S (w935739 q y)) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have e : w935739 (s • a + t • b) y = s • w935739 a y + t • w935739 b y := by
    funext o; cases o <;> simp [Convex.combo_self hst]
  simpa only [e] using (F.v851777 S).2 trivial trivial hs ht hst

theorem v847862 {y : V → v297605} {a b : v297605} (ha : a ∈ segment ℝ (y u) b) :
    F.val (w156992 (v224196 T u c) (w166104 a b y)) ≤ F.val (w156992 (w128327 T u c) (w935739 b y)) :=
  ((w150191 F (v224196 T u c) (w935739 b y)).le_on_segment trivial trivial ha).trans
    (max_le (w034060 T u c F.tov412880 y b) (w150194 T u c F.tov412880 y b))

end w357961.v174784.w647763
