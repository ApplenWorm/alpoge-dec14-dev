module

public import P.M84332
import P.M21307
import P.M35010
import P.M60539

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w560388.w779380.w935690
open w322504 v747052

variable {R : Type} [CommRing R]

section System
variable {M : v747052.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem w619244 (t : Matrix κ κ M.w775052) (B : M.Sub κ) : ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - w965147 t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.w747238 (Matrix.fromCols (-t) 1)).v663963
    (w996693 R (Sum.elim (fun k => (.inl (), k)) fun k => (.inr (), k))), fun x => Sub.w336600.trans ?_⟩
  refine iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [w442151, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem w187899 (hBA : B ≤ A) (t : Matrix κ κ M.w775052) (hA : A.w499642 t ≤ A) (hB : B.w499642 t ≤ B) :
    ∃ g : (v747052.v728589 A B hBA).w775052, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨w965147 t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  let g : Module.End R (v747052.v728589 A B hBA).W :=
    Submodule.mapQ _ _ ((w965147 t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩
  obtain ⟨X, hX⟩ := w619244 t B
  have w581994 : B.w581994 (Unit ⊕ Unit) ≤ X := fun x hx =>
    (hX x).2 (B.1.sub_mem (Sub.w538399.1 hx _) (hB ⟨_, Sub.w538399.1 hx _, rfl⟩))
  have lift : w062822 (w629082 hBA X) = X ⊓ A.w581994 _ := by
    rw [w799046, sup_eq_left.2 (le_inf w581994 (w179441.w900477 hBA))]
  refine ⟨⟨g, _, (w629082 hBA X).2, fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := w219305.v153612 (hBA := hBA) y
  refine (w219305.w075339 (hBA := hBA) x).trans ?_
  rw [lift]
  refine (and_iff_left (Sub.w538399.2 fun i => (x i).2)).trans ((hX _).trans ?_)
  exact (Submodule.Quotient.eq (B.1.comap A.1.subtype) (x := x (.inr ()))
    (y := ⟨w965147 t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩)).symm
end System

variable {M : w322504.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev v500975 (x : a.1) : (M.w023390 b a h).tov747052.W := Submodule.Quotient.mk x

theorem w683991 {x : a.1} : v500975 h x = 0 ↔ x.1 ∈ b.1 := Submodule.Quotient.mk_eq_zero _

theorem w310028 {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.w023390 b a h).tov747052.W} :
    y ∈ (w991543 h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => v500975 h x := by
  have key : ∀ x : a.1, (fun _ => v500975 h x) ∈ (w991543 h Unit S).1 ↔ x.1 ∈ (S ⊔ b).1 := fun x => by
    refine (w219305.w075339 (hBA := h) (S := w991543 h Unit S) fun _ => x).trans
      ((w179441.w605476 (T := w991543 h Unit S) (x := x.1)).symm.trans ?_)
    rw [w179441.w645085, Sub.w972527, Sub.w972527, inf_eq_left.2 hS]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => v500975 h x := funext fun _ => hx.symm
    obtain ⟨s, hs, z, hz, e⟩ := Submodule.mem_sup.1 ((key x).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    change x.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def w490794 (f : M.tov747052.w775052) (g : (M.w023390 b a h).tov747052.w775052) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (v500975 h x) = v500975 h y

theorem w639715 (f : M.tov747052.w775052) (ha : a.v945542 f ≤ a) (hb : b.v945542 f ≤ b) : ∃ g, w490794 h f g := by
  have act : ∀ x : Unit → M.tov747052.W, w965147 (Matrix.of fun _ _ : Unit => f) x = fun k => f.1 (x k) := fun x => by
    funext k
    simp [w442151]
  obtain ⟨g, hg⟩ := w187899 h (Matrix.of fun _ _ : Unit => f)
    (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ ha ⟨x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ hb ⟨x, hx, rfl⟩)
  exact ⟨g, fun x y e => (hg x).trans (congrArg (v500975 h) (Subtype.ext ((act x.1).trans e)))⟩

theorem w666769 {g g' : (M.w023390 b a h).tov747052.w775052} (e : ∀ x, g.1 (v500975 h x) = g'.1 (v500975 h x)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact e x)

theorem w359534 (r : R) : w490794 h (algebraMap R _ r) (algebraMap R _ r) := fun x y e => by
  obtain rfl : r • x = y := Subtype.ext e
  rfl

namespace w490794
variable {h} {f f' : M.tov747052.w775052} {g g' : (M.w023390 b a h).tov747052.w775052}

theorem apply (hg : w490794 h f g) (ha : a.v945542 f ≤ a) (x : a.1) :
    g.1 (v500975 h x) = v500975 h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ := hg _ _ rfl

theorem v633342 (hg : w490794 h f g) (hg' : w490794 h f g') (ha : a.v945542 f ≤ a) : g = g' :=
  w666769 h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : w490794 h f g) (hg' : w490794 h f' g') (ha' : a.v945542 f' ≤ a) : w490794 h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : w490794 h f g) (hg' : w490794 h f' g') (ha : a.v945542 f ≤ a) (ha' : a.v945542 f' ≤ a) :
    w490794 h (f + f') (g + g') := fun x y e => by
  obtain rfl : (⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ : a.1) + ⟨fun k => f'.1 (x.1 k), ha' ⟨x.1, x.2, rfl⟩⟩ = y :=
    Subtype.ext e
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem w700764 (hg : w490794 h f g) (ha : a.v945542 f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (w991543 h Unit S).v945542 g = w991543 h Unit (S.v945542 f) := by
  have w296595 : S.v945542 f ≤ a := ((Sub.w702029 f).monotone_l hS).trans ha
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (w310028 h hS).1 hz
    exact (w310028 h w296595).2 ⟨_, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨z, ⟨x, hx, e⟩, rfl⟩ := (w310028 h w296595).1 hy
    exact ⟨_, (w310028 h hS).2 ⟨⟨x, hS hx⟩, hx, rfl⟩, funext fun _ => hg ⟨x, hS hx⟩ z e⟩

theorem v217028 (hg : w490794 h f g) (ha : a.v945542 f ≤ a) : g = 0 ↔ a.v945542 f ≤ b := by
  constructor
  · rintro rfl _ ⟨x, hx, rfl⟩
    exact (w683991 h).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun l => w666769 h fun x => (hg.apply ha x).trans ((w683991 h).2 (l ⟨x.1, x.2, rfl⟩))
end w490794

end w357961.w560388.w779380.w935690
