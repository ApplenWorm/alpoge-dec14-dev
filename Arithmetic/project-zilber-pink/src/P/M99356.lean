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
theorem w809576 (g : OnePoint K → ℝ) : ∑ v ∈ w977391 p K, g v = ∑ t, g (v343061 p t) :=
  Finset.sum_map _ _ _
theorem w342111 (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g
theorem w933917 (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [w342111, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
theorem w751799 (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift (s b : ZMod p) : ∑ a, g s (a + s * b) = ∑ a, g s a :=
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have swap : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, g s (a + s * b) =
      ∑ b : ZMod p, ∑ s : ZMod p, ∑ a : ZMod p, g s (a + s * b) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  simp only [Finset.sum_add_distrib, swap, shift, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, w342111 (fun j => ∑ a, g j a)]
  ring

variable [Infinite K]
theorem w196952 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, w327685 (y t) R) (s : OnePoint K) :
    (w674138 (w977391 p K) (w252820 p y) R s).v463997 = ∑ t, (y t).v463997 := by
  delta w674138
  rw [v999155.w818702 _ (w420380 s)]
  delta w272594
  rw [Fintype.sum_equiv (w977391 p K).equivFin.symm _ (fun v => (w381057 R (w252820 p y v.1)).v463997)
      fun _ => rfl, Finset.sum_coe_sort (w977391 p K) fun v => (w381057 R (w252820 p y v)).v463997, w809576]
  exact Finset.sum_congr rfl fun t _ => by rw [w568373, (hy t).w381057]
omit [Infinite K] in
theorem w779028 (b : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : v174840 M) (s : OnePoint K) :
    (b.w467236 g hg c).v463997 = (b.v892529 (v749107 s)).v463997 := by
  rw [w560912.w740753, w560912.w740753]
  congr 1 with a
  delta w569116.w467236 w569116.v892529
  simp only [w023178.w120855, w322504.w230914, w657597.w453610 _ (w420380 s), w657597.w304464 hg]
variable (P : w209440 p M)
theorem w976784 (j : OnePoint (ZMod p)) : (P.w006783 j).v463997 = P.c.z.v463997 + ∑ a, (P.z j a).v463997 := by
  have hy (t : OnePoint (ZMod p)) : w327685 (t.elim P.c.z (P.z j)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.c.int | coe a => exact P.int j a
  exact (w196952 hy OnePoint.infty).trans (w342111 _)
theorem w703132 (a b : ZMod p) :
    (P.w479898 a b).v463997 = (P.z OnePoint.infty b).v463997 + ∑ s : ZMod p, (P.z s (a + s * b)).v463997 := by
  have hy (t : OnePoint (ZMod p)) : w327685 (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.int _ b | coe s => exact P.int s _
  exact (w196952 hy OnePoint.infty).trans (w342111 _)
theorem w564652 (j : OnePoint (ZMod p)) : (P.H j).v463997 = P.c.z.v463997 + ∑ a, (P.z j a).v463997 :=
  (w779028 _ _ _ OnePoint.infty).trans (w976784 P j)
theorem w787356 (hH : ∀ j, w327685 (P.H j) ((p + 1) * P.c.R)) :
    P.v821188.v463997 = P.c.z.v463997 + ∑ j, ∑ a, (P.z j a).v463997 := by
  delta w209440.v821188
  rw [w560912.w115079, w560912.w064075, w196952 hH, P.c.w224517.v463997,
    Finset.sum_congr rfl fun j _ => w564652 P j, Finset.sum_add_distrib, w933917, NNReal.coe_natCast]
  ring
theorem w333477 : ∑ j, (P.w006783 j).v463997 + ∑ a, ∑ b, (P.w479898 a b).v463997 =
    (p + 1) * (P.c.z.v463997 + ∑ j, ∑ a, (P.z j a).v463997) := by
  rw [Finset.sum_congr rfl fun j _ => w976784 P j,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => w703132 P a b,
    w751799 fun j a => (P.z j a).v463997, Finset.sum_add_distrib, w933917]
  ring

end w065490
end w357961.w080701
