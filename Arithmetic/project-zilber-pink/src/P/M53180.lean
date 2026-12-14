import P.M77963
import P.M94070
import P.M60153
import P.M93026

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988.w813371
open w581521 Filter Topology K Matrix
open scoped Polynomial
open Polynomial (aeval)

section
variable {s : Sc} {i j n : ℕ} {α : Type} [v405338 ℝ α] {f : α → ℝ}
class w497977 (s : Sc) (p : ℤ[X]) (j : outParam ℕ) : Prop where h : p.natDegree ≤ s.v836415 j ∧ ∀ i, |p.coeff i| ≤ s.v836415 j
instance v751435 {p : ℤ[X]} [u : w497977 s p i] [h : v921748 ℝ s f j] : v921748 ℝ s (fun a => aeval (f a) p) (max i j + 5) :=
  have : w219439 s (v811181 ℝ α) j := ⟨h.c⟩
  have : w219439 s p.natDegree i := ⟨u.h.1⟩
  have : ∀ k, w219439 s (p.coeff k).natAbs i := fun k => .v146156 (u.h.2 k)
  (inferInstance : v921748 ℝ s (fun a => ∑ k : Fin (p.natDegree + 1), (p.coeff k : ℝ) * f a ^ k.1) _).up'.v694194 fun a => by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range]; simp only [zsmul_eq_mul]
instance v104270 {G : w427199 n ℤ[X]} [∀ x y, w497977 s (G x y) i] [h : v921748 ℝ s f j] : v921748 ℝ s (fun a => G.map (aeval (f a))) (max i j + 5) :=
  .v152324 h.up.c fun x y => v751435 (p := G x y)
end

variable {D : w063846} {R b : ℕ} {F : ℕ → ℕ}
theorem w727795 (s : w224615 D R) : ∃ a : Fin (D.n + 1) → w295602 D.n ℤ, (∀ l, (∃ x ∈ D.X, w234091.w776185 D x (w684624 (a l))) ∧ ∀ i, |a l i| ≤ A 103 R) ∧
    ∀ i, a i.succ = a 0 + Pi.single i 1 := by
  have := v783589.w175094.w975141 s.1
  have : w387423 (w975141 s.1) D 0 := ⟨s⟩
  obtain ⟨p, q⟩ := w765904 (w693945.w641148 s.1) (w402775 (w975141 s.1) 100) (v439092 D) (w693945.w400815 (j := 1) (k := 100)).le
  have t := w693945.ad s.1 (w693945.v665522 s.1 (j := 101) le_rfl le_rfl) (w693945.w220534 s.1 (a := 1) (by omega))
  generalize A (1 + 100) R = u at p q t
  refine ⟨fun l i => ⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0, fun l => ?_, fun i => funext fun k => ?_⟩
  · have e : ∀ i, |((⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0 : ℤ) : ℝ) - u * D.y₀ i| ≤ 1 := fun i => by
      have := Int.floor_le (u * D.y₀ i)
      have := Int.lt_floor_add_one (u * D.y₀ i)
      rw [abs_le]
      split_ifs <;> push_cast <;> constructor <;> linarith
    refine ⟨q _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => le_of_eq_of_le (congrArg (|· - u * D.y₀ i|) (Rat.cast_intCast _)) (e i)),
      fun i => le_trans ?_ (Nat.cast_le.2 t)⟩
    have k := (abs_sub_abs_le_abs_sub _ _).trans (e i)
    have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm D.y₀ i).trans p) u.cast_nonneg
    rw [abs_mul, Nat.abs_cast, ← Int.cast_abs, ← Real.norm_eq_abs] at k
    exact (Int.cast_le (R := ℝ)).1 (by rw [Int.cast_natCast, Nat.cast_succ, Nat.cast_mul]; linarith)
  · simp [Pi.single_apply, (Fin.succ_ne_zero k).symm, eq_comm]

variable {a : Fin (D.n + 1) → w295602 D.n ℤ} {G : Fin (D.n + 1) → w427199 D.n ℤ[X]} {q : Fin (D.n + 1) → ℤ[X]} {μ : Fin (D.n + 1) → ℕ}
variable (c : ∀ l, w209888.w656009 D (a l) R (G l) (q l) (μ l))
include c
theorem w210103 (s : w224615 D R) : w580425 (A 150 R) (v568754 R G q) := by
  have := v783589.w175094.w975141 s.1
  have : w387423 (w975141 s.1) D 0 := ⟨s⟩
  have : ∀ l, w497977 (w975141 s.1) (q l) 0 := fun l => ⟨(c l).sz.2.2 _ (Set.mem_insert _ _)⟩
  have : ∀ l i j, w497977 (w975141 s.1) (G l i j) 0 := fun l i j => ⟨(c l).sz.2.2 _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩
  unfold v568754
  exact w402775 (w975141 s.1) 150
omit c
theorem v565840 (g : w265480 F) (e : w220970 F) : w904492 (w733626 F) := fun D R b s l => by
  obtain ⟨a, ha, sp⟩ := w727795 s
  choose x hx hd using fun l => (ha l).1
  choose G q μ c using fun l => w139441.at e g s 12 13 (by omega) _ (hx l) (a l) (hd l) fun i =>
    ((ha l).2 i).trans (Nat.cast_le.2 (w283641 g R (i := 0)))
  have t := w099830 g s 13
  have : w387423 (w975141 t.1) D 0 := ⟨t⟩
  exact (w079781 c (u := (w975141 t.1).v836415 151) (w693945.w220534 t.1 (a := 1) (j := 151) (by omega))
    (w765904 (w693945.w641148 t.1) (w210103 c t) (w804608 c sp) (w693945.w400815 (j := 1) (k := 150)).le)
    ((o097893 (w975141 t.1) _ 170).trans ((w283641 g R (j := 170) (k := 40)).trans (w298627 g l)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun x m => h.2.2 x (w580305 (J.w844177 g (a := 0) (by omega) R) m)⟩

end w399838.w276988.w813371
