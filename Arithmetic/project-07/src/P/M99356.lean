module

public import P.M30052
import P.M58294

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
namespace w065490
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem w568373 (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : w252820 p y (v343061 p t) = y t :=
  congrArg y (Function.leftInverse_invFun (v343061 p).injective t)

theorem w809576 (g : OnePoint K → ℝ) : ∑ v ∈ w977391 p K, g v = ∑ t, g (v343061 p t) := Finset.sum_map ..

theorem w342111 (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g

theorem w933917 (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [w342111, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem w751799 (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift : ∀ s b : ZMod p, ∑ a, g s (a + s * b) = ∑ a, g s a := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) (g s)
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_comm (f := fun a (s : ZMod p) => g s (a + s * _)), shift,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, w342111, mul_add]

variable [Infinite K]

theorem w196952 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, w327685 (y t) R) (s : OnePoint K) :
    (w674138 (w977391 p K) (w252820 p y) R s).v463997 = ∑ t, (y t).v463997 := by
  have w501155 : ∀ v, (w272594 (w977391 p K) (w252820 p y) R).z v = w252820 p y ((w977391 p K).equivFin.symm v).1 := fun v =>
    (hy _).w381057
  rw [w674138, v999155.w818702 _ (w420380 s)]
  simp only [w501155]
  rw [(w977391 p K).equivFin.symm.sum_comp fun v => (w252820 p y v.1).v463997,
    Finset.sum_coe_sort _ fun v => (w252820 p y v).v463997, w809576]
  simp only [w568373]

omit [Infinite K] in
theorem w779028 (b : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : v174840 M) (s : OnePoint K) :
    (b.w467236 g hg c).v463997 = (b.v892529 (v749107 s)).v463997 := by
  simp only [w560912.w740753, w569116.w467236, w569116.v892529, w023178.w120855, w322504.w230914, w657597.w304464 hg,
    w657597.w453610 _ (w420380 s)]

variable (P : w209440 p M)

theorem w976784 (j : OnePoint (ZMod p)) : (P.w006783 j).v463997 = P.c.z.v463997 + ∑ a, (P.z j a).v463997 :=
  (w196952 (fun t => by cases t; exacts [P.c.int, P.int j _]) _).trans (w342111 _)

theorem w703132 (a b : ZMod p) :
    (P.w479898 a b).v463997 = (P.z OnePoint.infty b).v463997 + ∑ s : ZMod p, (P.z s (a + s * b)).v463997 :=
  (w196952 (fun t => by cases t <;> exact P.int _ _) _).trans (w342111 _)

theorem w564652 (j : OnePoint (ZMod p)) : (P.H j).v463997 = P.c.z.v463997 + ∑ a, (P.z j a).v463997 :=
  (w779028 _ _ _ OnePoint.infty).trans (w976784 P j)

theorem w787356 (hH : ∀ j, w327685 (P.H j) ((p + 1) * P.c.R)) :
    P.v821188.v463997 = P.c.z.v463997 + ∑ j, ∑ a, (P.z j a).v463997 := by
  rw [w209440.v821188, w560912.w115079, w196952 hH, w560912.w064075]
  simp only [w564652, Finset.sum_add_distrib, w933917, NNReal.coe_natCast]
  linear_combination p * P.c.w224517.w573892

theorem w333477 : ∑ j, (P.w006783 j).v463997 + ∑ a, ∑ b, (P.w479898 a b).v463997 =
    (p + 1) * (P.c.z.v463997 + ∑ j, ∑ a, (P.z j a).v463997) := by
  simp only [w976784, w703132]
  rw [w751799 fun j a => (P.z j a).v463997, Finset.sum_add_distrib, w933917]
  ring

end w065490
end w357961.w080701
