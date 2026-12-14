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

theorem w619244 (t : Matrix κ κ M.w775052) (B : M.Sub κ) :
    ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - w965147 t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.w747238 (Matrix.fromCols (-t) 1)).v663963
    (w996693 R (Sum.elim (Prod.mk (.inl ())) (Prod.mk (.inr ())))),
    fun x => Sub.w336600.trans (iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_)))⟩
  simp [w442151, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem w187899 (hBA : B ≤ A) (t : Matrix κ κ M.w775052) (hA : A.w499642 t ≤ A)
    (hB : B.w499642 t ≤ B) :
    ∃ g : (v747052.v728589 A B hBA).w775052, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨w965147 t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  obtain ⟨X, hX⟩ := w619244 t B
  have hBX : B.w581994 _ ≤ X := fun z hz =>
    (hX z).2 (sub_mem (Sub.w538399.1 hz _) (hB ⟨_, Sub.w538399.1 hz _, rfl⟩))
  refine ⟨⟨(B.1.comap A.1.subtype).mapQ (B.1.comap A.1.subtype)
    ((w965147 t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩,
    (w629082 hBA X).1, (w629082 hBA X).2, fun y => ?_⟩, fun x => rfl⟩
  obtain ⟨x, rfl⟩ := w219305.v153612 y
  refine (w219305.w075339 (S := w629082 hBA X) x).trans ?_
  rw [w799046, sup_eq_left.2 (le_inf hBX (w179441.w900477 hBA))]
  refine (Submodule.mem_inf.trans (and_iff_left (Sub.w538399.2 fun i => (x i).2))).trans
    ((hX _).trans ?_)
  show _ ↔ Submodule.Quotient.mk (x (.inr ())) =
    Submodule.Quotient.mk (⟨w965147 t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩ : A.1)
  rw [Submodule.Quotient.eq]
  exact Iff.rfl
end System

variable {M : w322504.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev v500975 (x : a.1) : (M.w023390 b a h).tov747052.W := Submodule.Quotient.mk x

theorem w310028 {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.w023390 b a h).tov747052.W} :
    y ∈ (w991543 h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => v500975 h x := by
  have key : ∀ v : a.1, (fun _ => v500975 h v) ∈ (w991543 h Unit S).1 ↔ v.1 ∈ (S ⊔ b).1 := fun v => by
    have := (w219305.w075339 (S := w991543 h Unit S) fun _ => v).trans
      (w179441.w605476 (T := w991543 h Unit S) (x := v.1)).symm
    rwa [w179441.w645085, Sub.w972527, Sub.w972527, inf_eq_left.2 hS] at this
  constructor
  · intro hy
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => v500975 h w := funext fun _ => hw.symm
    obtain ⟨s, hs, c, hc, e⟩ := Submodule.mem_sup.1 ((key w).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    show w.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def w490794 (f : M.tov747052.w775052) (g : (M.w023390 b a h).tov747052.w775052) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (v500975 h x) = v500975 h y

theorem w639715 (f : M.tov747052.w775052) (ha : a.v945542 f ≤ a) (hb : b.v945542 f ≤ b) :
    ∃ g, w490794 h f g := by
  have e : ∀ y, w965147 (fun _ _ => f : Matrix Unit Unit M.tov747052.w775052) y = fun k => f.1 (y k) :=
    fun y => funext fun k => (w442151 _ y k).trans (Fintype.sum_unique _)
  obtain ⟨g, hg⟩ := w187899 h (fun _ _ => f)
    (fun z ⟨y, hy, hz⟩ => ha ⟨y, hy, (e y).symm.trans hz⟩)
    (fun z ⟨y, hy, hz⟩ => hb ⟨y, hy, (e y).symm.trans hz⟩)
  exact ⟨g, fun x y hxy => (hg x).trans (congrArg _ (Subtype.ext ((e x.1).trans hxy)))⟩

theorem w666769 {g g' : (M.w023390 b a h).tov747052.w775052} (e : ∀ x, g.1 (v500975 h x) = g'.1 (v500975 h x)) :
    g = g' :=
  Subtype.ext (Submodule.linearMap_qext _ (LinearMap.ext e))

theorem w359534 (r : R) : w490794 h (algebraMap R _ r) (algebraMap R _ r) := by
  intro x y e
  obtain rfl : y = r • x := Subtype.ext (by rw [← e]; ext k; simp)
  exact Module.algebraMap_end_apply R R (M.w023390 b a h).W r _

namespace w490794
variable {h} {f f' : M.tov747052.w775052} {g g' : (M.w023390 b a h).tov747052.w775052}

theorem apply (hg : w490794 h f g) (ha : a.v945542 f ≤ a) (x : a.1) :
    g.1 (v500975 h x) = v500975 h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ :=
  hg x _ rfl

theorem v633342 (hg : w490794 h f g) (hg' : w490794 h f g') (ha : a.v945542 f ≤ a) : g = g' :=
  w666769 h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : w490794 h f g) (hg' : w490794 h f' g') (ha' : a.v945542 f' ≤ a) :
    w490794 h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : w490794 h f g) (hg' : w490794 h f' g') (ha : a.v945542 f ≤ a)
    (ha' : a.v945542 f' ≤ a) :
    w490794 h (f + f') (g + g') := fun x y e => by
  rw [show y = ⟨_, ha ⟨x.1, x.2, rfl⟩⟩ + ⟨_, ha' ⟨x.1, x.2, rfl⟩⟩ from Subtype.ext e.symm]
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem w700764 (hg : w490794 h f g) (ha : a.v945542 f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (w991543 h Unit S).v945542 g = w991543 h Unit (S.v945542 f) := by
  have w296595 : S.v945542 f ≤ a := ((Sub.w702029 f).monotone_l hS).trans ha
  refine v747052.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (w310028 h hS).1 hz
    exact (w310028 h w296595).2
      ⟨⟨_, ha ⟨x.1, x.2, rfl⟩⟩, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨x, ⟨s, hs, e⟩, rfl⟩ := (w310028 h w296595).1 hy
    exact ⟨_, (w310028 h hS).2 ⟨⟨s, hS hs⟩, hs, rfl⟩, funext fun _ => hg _ _ e⟩

theorem v217028 (hg : w490794 h f g) (ha : a.v945542 f ≤ a) : g = 0 ↔ a.v945542 f ≤ b := by
  constructor
  · rintro rfl z ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (b.1.comap a.1.subtype)).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun hb => w666769 h fun x =>
      (hg.apply ha x).trans ((Submodule.Quotient.mk_eq_zero _).2 (hb ⟨x.1, x.2, rfl⟩))
end w490794

end w357961.w560388.w779380.w935690
