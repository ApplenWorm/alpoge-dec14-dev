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

theorem w132382 : F.val (w156992 T y) ≤ F.val (w156992 (w128327 T u c) (w935739 (y u) y)) := by
  have hy : w935739 (y u) y = y ∘ fun o : Option V => o.getD u := by
    ext (_ | v) <;> rfl
  rw [hy]
  exact F.w493881 (X := fun _ => X × I) (fun o : Option V => o.getD u) _ _ (fun _ _ => 1)
    (fun _ a => (a, c a)) (fun z => by simp [w128327]) y

theorem w292087 : F.val (w156992 (v224196 T u c) (w166104 q p y)) ≤ F.val (w156992 (v224196 T u c) (w166104 p q y)) := by
  let h : Option (Option V) → Option (Option V) := fun o => o.elim (some none) fun o' => o'.elim none (some ∘ some)
  have hy : w166104 p q y = w166104 q p y ∘ h := by
    ext (_ | _ | v) <;> rfl
  rw [hy]
  exact F.w493881 (X := fun _ => X × I) h _ _ (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem w034060 :
    F.val (w156992 (v224196 T u c) (w166104 (y u) p y)) ≤ F.val (w156992 (w128327 T u c) (w935739 p y)) := by
  have hy : w166104 (y u) p y = w935739 p y ∘ fun o => o.getD (some u) := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.v163401 (v949032.v121055 (fun o a => if o = some u ∧ c (a (some (some u))).1 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single (some u) (fun v _ w573381 => by simp [w573381]) (by simp)]
  simp only [push, v224196, w128327, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  split_ifs <;> simp_all

theorem w150194 :
    F.val (w156992 (v224196 T u c) (w166104 p p y)) ≤ F.val (w156992 (w128327 T u c) (w935739 p y)) := by
  have hy : w166104 p p y = w935739 p y ∘ fun o => o.getD none := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.v163401 (v949032.v121055 (fun o a => if o = none ∧ (a (some none)).2 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single none (fun v _ w573381 => by simp [w573381]) (by simp)]
  simp only [push, v224196, w128327, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  by_cases h : c (z (some u) (some (some u))).1 = (z none (some none)).2
  · simp [h]
  · simp [h]
end w924222

variable (F : Flat)

theorem w150191 {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W] [∀ o, Fintype (Y o)]
    (S : (∀ o, Y o) → ℚ) (y : W → v297605) : ConvexOn ℝ Set.univ fun q => F.val (w156992 S (w935739 q y)) := by
  refine ⟨convex_univ, fun q _ q' _ a b ha hb hab => ?_⟩
  have : w935739 (a • q + b • q') y = a • w935739 q y + b • w935739 q' y := by
    funext o
    rcases o with _ | v
    · rfl
    · exact (Convex.combo_self hab (y v)).symm
  simp only [this]
  exact (F.v851777 S).2 trivial trivial ha hb hab

theorem v847862 {y : V → v297605} {a b : v297605} (ha : a ∈ segment ℝ (y u) b) :
    F.val (w156992 (v224196 T u c) (w166104 a b y)) ≤ F.val (w156992 (w128327 T u c) (w935739 b y)) :=
  ((w150191 F (v224196 T u c) (w935739 b y)).le_on_segment trivial trivial ha).trans
    (max_le (w034060 T u c F.tov412880 y b) (w150194 T u c F.tov412880 y b))

end w357961.v174784.w647763
