module
public import Q.M05996
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace w933934
open Finset w552359
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D w886607 X : Type} [Fintype D] [Fintype w886607]

abbrev w084172 (D w886607 : Type) := (Bool × D × D) ⊕ w886607
abbrev w161820 (D w886607 : Type) := D × D × D × w886607
abbrev w050441 (D w886607 : Type) := {k : D × w084172 D w886607 × w084172 D w886607 // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def v994369 (g : w161820 D w886607) : D × w084172 D w886607 × w084172 D w886607 := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def v357555 (g : w161820 D w886607) : D × w084172 D w886607 × w084172 D w886607 := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma w776957 : (Sum.elim Subtype.val (Sum.elim v994369 v357555) :
    w050441 D w886607 ⊕ w161820 D w886607 ⊕ w161820 D w886607 → D × w084172 D w886607 × w084172 D w886607).Bijective := by
  refine ⟨?_, fun ⟨d, l, m⟩ => ?_⟩
  · rintro (⟨k, hk⟩ | g | g) (⟨k', hk'⟩ | g' | g') h <;>
      simp_all [v994369, v357555] <;> subst_vars <;> simp_all [Prod.ext_iff]
  · rcases l with ⟨_ | _, t, u⟩ | a <;> rcases m with m | s
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, d, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (d, t, u, s)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def w169351 : Bool → w084172 D w886607 → w084172 D w886607
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma w028786 (b) (l : w084172 D w886607) : w169351 b (w169351 b l) = l := by
  cases b <;> cases l <;> rfl
@[simp] lemma w160969 (b) (l : w886607) : w169351 (D := D) b (.inr l) = .inr l := by
  cases b <;> rfl
def w649824 (b b' : Bool) (k : w050441 D w886607) : w050441 D w886607 := ⟨(k.1.1, w169351 b k.1.2.1, w169351 b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma w553947 (b : Bool) (b' : D → Bool) :
    Function.Involutive fun k : w050441 D w886607 => w649824 b (b' k.1.1) k := by
  intro k; exact Subtype.ext (by simp [w649824])
def v075571 (π : D → Equiv.Perm X) : w084172 D w886607 → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def w733344 (g : w161820 D w886607) : Fin 4 → w084172 D w886607 := ![(v994369 g).2.1, (v357555 g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def v424036 (π : D → Equiv.Perm X) (g : w161820 D w886607) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def w356495 (π : D → Equiv.Perm X) : w050441 D w886607 ⊕ w161820 D w886607 → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (v075571 π k.1.2.2 * π k.1.1) (v075571 π k.1.2.1))
    fun g b => π (cond b g.2.1 g.1)

end
end w933934
