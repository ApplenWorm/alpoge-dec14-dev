module

public import P.M62390
public import P.M04575
import P.M86677
import P.M22454

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

open Polynomial in
theorem w122891 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) (v : Fin k) (w573381 : E.g v 0 1 ≠ 0)
    (a : ℤ) (i : ℕ) : ∀ m e : ℕ, m + i = e →
      v747052.Sub.v663963 (w904492.w165934 (X ^ i : ℚ[X]) m e) (w211527 E v a e) = w211527 E v a m := by
  induction i with
  | zero =>
    intro m e h
    subst h
    simp [w904492.w042289.w672041]
  | succ i ih =>
    intro m e h
    subst h
    have hp : (X : ℚ[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← w904492.w042289.w250377 (X ^ i) hp, ← v747052.Sub.v915491,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : w904492.w165934 (X : ℚ[X]) m (m + 1) = w904492.w271316 (1 : ℚ) 0 m := by
      rw [w904492.w132857]; simp
    rw [hl]
    exact w458389 E v a m (by simpa using w573381)

open Polynomial in
theorem w099942 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) (h₀ : E.w932892 (0, 1)) (s : Fin k → ℕ) (n : ℤ)
    {e i : ℕ} (hi : i ≤ e) : w067366 i (w868010 E s n e) = w868010 E s n (e - i) := by
  have hc : w837720 ℚ (w904492.w165934 (X ^ i : ℤ[X]) (e - i) e) = w904492.w165934 (X ^ i : ℚ[X]) (e - i) e := by
    change (w904492.w165934 (X ^ i : ℤ[X]) (e - i) e).map (Int.castRingHom ℚ) = _
    rw [w904492.w095231]
    simp
  unfold w067366 w868010
  rw [hc, w322504.v693648]
  refine iInf_congr fun v => ?_
  have w573381 : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [w904492.v999155.v957874] using this
  exact w122891 E v w573381 _ i (e - i) e (Nat.sub_add_cancel hi)

end w883580
