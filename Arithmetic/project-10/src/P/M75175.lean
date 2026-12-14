module

public import P.M54509
import P.M86432

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w439130.E.w175802
open w357961 w357961.w075803 w357961.w560388 w903466 w919496

private theorem w900617 (A : v746865) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) = val U := A.w884336 P U

private theorem w232561 (A : v746865) (d : v622112 A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.v968609 U) (h' : A.v968609 U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.w640768 P U U' := by
  have fin := v746865.w892656 P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (v746865.w999643 h h'))
  have cast : ∀ (K : Type) [CommRing K],
      w837720 K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.w738573 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (v746865.w550236 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [w322504.w462199 le, ← v746865.w868590, ← v746865.w241798] at bound
  simpa only [v746865.w550236, cast, A.w099784, v747052.Sub.w182493, v747052.Sub.v117787, w322504.w230914] using bound

theorem w636212 : w588463 := by
  intro A d P U U' h h'
  have bound := w232561 A d P h h'
  rw [w640794, w217093 ((A.red P).mono.le_map_sup U U'), w217093 ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := w391512 U U'
  have below := w391512 (A.red P U) (A.red P U')
  simp only [w900617] at bound below ⊢
  linarith

private theorem w665369 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    v560712 (a ⊔ a') (b ⊔ b') ≤ v560712 a b + v560712 a' b' := by
  have right := w886451 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [w654087 (a ⊔ a') (b ⊔ a') (b ⊔ b'), w886451 a b a']

private theorem w570256 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    v560712 (a ⊓ a') (b ⊓ b') ≤ v560712 a b + v560712 a' b' := by
  have right := w899867 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [w654087 (a ⊓ a') (b ⊓ a') (b ⊓ b'), w899867 a b a']

private theorem w151701 (A : v746865) {α : Type} (f : α → A.M.Sub Unit) (x : w689164 α)
    (hx : x.v783589 (fun a => A.v968609 (f a))) : A.v968609 (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact v746865.w842092 (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact v746865.w067405 (ih hx.1) (ih' hx.2)

theorem w937833 : w831676 := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show v560712 (A.red P (f a)) (V a) ≤ v560712 (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (w151701 A f x hx.1) (w151701 A f y hx.2)
    have t := w654087 (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := w665369 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have w674330 := ih hx.1
    have w399631 := ih' hx.2
    show v560712 (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (w966652 (fun a => v560712 (A.red P (f a)) (V a)) x + w966652 (fun a => v560712 (A.red P (f a)) (V a)) y) +
      (w193843 A P f x + w193843 A P f y + A.w640768 P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (w151701 A f x hx.1) (w151701 A f y hx.2)
    have t := w654087 (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := w570256 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have w674330 := ih hx.1
    have w399631 := ih' hx.2
    show v560712 (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (w966652 (fun a => v560712 (A.red P (f a)) (V a)) x + w966652 (fun a => v560712 (A.red P (f a)) (V a)) y) +
      (w193843 A P f x + w193843 A P f y + A.w640768 P (x.eval f) (y.eval f))
    linarith [e.2]

end w439130.E.w175802
