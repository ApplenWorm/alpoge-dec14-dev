import P.M18848
import P.M15881

namespace w595962

open w807688

section
variable {X : Type} (T : X → X → Bool)

def v879284 (l : List X) : List X := l.foldr (fun x k => bif k.any (T x) then k else x :: k) []

theorem w041444 (l : List X) : (v879284 T l).Sublist l ∧ ((v879284 T l).Pairwise fun x y => T x y = false) ∧
    ∀ x ∈ l, x ∈ v879284 T l ∨ ∃ y ∈ v879284 T l, T x y = true := by
  induction l with
  | nil => simp [v879284]
  | cons a l ih =>
    have e : v879284 T (a :: l) = bif (v879284 T l).any (T a) then v879284 T l else a :: v879284 T l := rfl
    cases h : (v879284 T l).any (T a)
    · rw [e, h, Bool.cond_false]
      refine ⟨ih.1.cons_cons a, .cons (by simpa using h) ih.2.1, List.forall_mem_cons.2 ⟨.inl (.head _), fun x m => ?_⟩⟩
      exact (ih.2.2 x m).imp (.tail _) fun ⟨y, p, q⟩ => ⟨y, .tail _ p, q⟩
    · rw [e, h, Bool.cond_true]
      exact ⟨ih.1.cons a, ih.2.1, List.forall_mem_cons.2 ⟨.inr (by simpa using h), ih.2.2⟩⟩

private theorem w940720 {α : Type} [Primcodable α] [Primcodable X] {t : α → X → Bool} {l : α → List X}
    (ht : Computable fun x : α × X => t x.1 x.2) (hl : Computable l) : Computable fun a => (l a).any (t a) := by
  have c : Computable fun x : α × X × Bool => t x.1 x.2.1 :=
    ht.comp (g := fun x : α × X × Bool => (x.1, x.2.1)) (Computable.fst.pair (w823596.w686899.v206528 .snd))
  refine (w823596.w686899.foldr hl (h := fun a y b => bif t a y then true else b) (s := fun _ => false)
    (w823596.w686899.v966035 c (.const true) (w823596.w686899.snd .snd)) (.const false)).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons y k ih => rw [List.foldr_cons, ih, List.any_cons]; cases t a y <;> rfl

theorem w208881 {α : Type} [Primcodable α] [Primcodable X] {T : α → X → X → Bool} {l : α → List X}
    (hT : Computable fun x : α × X × X => T x.1 x.2.1 x.2.2) (hl : Computable l) :
    Computable fun a => v879284 (T a) (l a) := by
  have k : Computable fun x : α × X × List X => x.2.2 := w823596.w686899.snd .snd
  have g : Computable fun x : (α × X × List X) × X => (x.1.1, x.1.2.1, x.2) :=
    (w823596.w686899.v206528 .fst).pair ((w823596.w686899.v206528 (w823596.w686899.snd .fst)).pair .snd)
  have d := w940720 (t := fun (x : α × X × List X) y => T x.1 x.2.1 y) ((hT.comp g).of_eq fun _ => rfl) k
  have c : Computable fun x : α × X × List X => x.2.1 :: x.2.2 := Computable.list_cons.comp (w823596.w686899.v206528 .snd) k
  exact (w823596.w686899.foldr hl (h := fun a x k => bif k.any (T a x) then k else x :: k) (s := fun _ => [])
    (w823596.w686899.v966035 d k c) (.const [])).of_eq fun _ => rfl

end

open private w874488.v663963 w874488.w859746 from P.M10231 in
open CategoryTheory in
theorem w807485.w206666 {K : w870640} {x : w965667} {A B : w589644 K} (h : w807485 x B) (i : w926949 A B) :
    w807485 x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : w207321 A, (φ P).v207258 = P.v207258 ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, w874488.v663963 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [w874488.w859746 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (w874488.w859746 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (w874488.w859746 c f _ y).2 ?_⟩
    have : P.v207258 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end w595962
