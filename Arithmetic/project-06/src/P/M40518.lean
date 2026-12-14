module

public import P.M66684
public import P.M24916

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w982506
open v746865 w904492 v747052.Sub

theorem w716618 {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    w194281 e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have w837062 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have w641148 : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have w328917 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have w213939 : Real.log (2 * H) ≤ Real.log (2 * H * m) := Real.log_le_log (by positivity) (by nlinarith)
  have w942895 : Real.log (2 * (7 * m : ℕ)) ≤ 4 * Real.log (2 * H * m) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) w641148 4))
    rw [mul_pow]
    push_cast
    linarith [le_self_pow₀ hm' four_ne_zero]
  have count : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 6 * m ^ 2 := by
    have : 2 * R * (e - 1) ≤ 2 * m * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
    exact (by exact_mod_cast this : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 2 * m * (3 * m)).trans_eq (by ring)
  have first := mul_le_mul count w213939 w328917 (by positivity)
  have second : w894435 (e + 2 * (2 * R)) ≤ 28 * m ^ 2 * Real.log (2 * H * m) := by
    refine (w818903 (show e + 2 * (2 * R) ≤ 7 * m by omega)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left w942895 (Nat.cast_nonneg (7 * m))
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) (w328917.trans w213939)
    rw [w894435]
    push_cast at h₁ ⊢
    linarith
  rw [w194281, Real.log_pow, ← mul_assoc]
  linarith

variable {A : v746865} {k : ℕ} (E : w494126 A k)

abbrev v073241 (e : ℕ) : A.M.Sub (Fin e ⊕ w775258 E.R) := w550236 ⊤ (lam E.z E.R)
abbrev v924429 (e : ℕ) : Matrix (w775258 E.R) (Fin e ⊕ w775258 E.R) ℤ := v388986 (co E.w858857 E.R e)

theorem w782483 (e : ℕ) : E.w915440 e = (lam E.z E.R).v663963 (w837720 ℚ (co E.w858857 E.R e)) :=
  w344192 E.tov999155 E.cast E.one e

theorem w774523 {P : Nat.Primes} {E' : v999155 (A.res P).M k} (h : E.w540751 P E') (e : ℕ) :
    E'.w915440 e = (A.red P (lam E.z E.R)).v663963 (w837720 _ (co E.w858857 E.R e)) := by
  rw [w344192 E' h.1 E.one, w169860, h.2.2, funext h.2.1]

theorem w864523 {P : Nat.Primes} {E' : v999155 (A.res P).M k} (h : E.w540751 P E') (e : ℕ) :
    A.red P (E.w915440 e) ≤ E'.w915440 e := by
  rw [w782483, w774523 E h, ← top_inf_eq (v663963 _ (lam E.z E.R))]
  exact (w675803 P _ ⊤ _).trans inf_le_right

variable (d : v622112 A)

include d in
theorem w813951 {P : Nat.Primes} {E' : v999155 (A.res P).M k} (h : E.w540751 P E') (e : ℕ) :
    w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) ≤ A.w884184 P (v924429 E e) (v073241 E e) := by
  rw [w782483, w774523 E h]
  exact w869948 _ d (w621608 E) P

theorem w807627 (ν : v001272 A) {e m : ℕ} (hR : 1 ≤ E.w492462) (he : e ≤ 3 * m) (hm : E.w492462 ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.w664959 ν (E.z v) - d.w733565 ν (w373349 (v924429 E e) (v073241 E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (v924429 E e) (v073241 E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.w733565 ν (E.w915440 e) := by
  have hH := w587268 E hR
  have one : (1 : ℝ) ≤ (2 * E.H) ^ (e - 1) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have law := w800544 (co E.w858857 E.R e) d ν (w621608 E) one (w111518 E e) s hs
  rw [w426952, Fintype.card_fin, w160833, ← v999155.w492462, ← w782483] at law
  linarith [w716618 he hm (hR.trans hm) hH]

theorem w833699 (ν : v001272 A) {e : ℕ} (he : 2 * E.w492462 ≤ e) :
    ∑ v, -d.w664959 ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.w733565 ν (E.w915440 e) := by
  rcases Nat.eq_zero_or_pos E.w492462 with hR | hR
  · have empty : IsEmpty (w775258 E.R) := Fintype.card_eq_zero_iff.1 (by rw [w160833, ← v999155.w492462, hR])
    have top : lam E.z E.R = ⊤ := by rw [lam, ← w800802, Subsingleton.elim (fun _ : w775258 E.R => _) _]
    have log : 0 ≤ Real.log (2 * E.H * e) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * e)
    rw [← w426952, w782483, top, v726718, d.w780555, d.w780555, zero_sub, neg_nonpos]
    positivity
  · have law := w807627 E d ν (e := e) (m := e) hR (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
    rwa [w373349, w464356, w030946 _ _ (w027688 E.tov999155 E.cast E.one he), d.w780555, sub_zero,
      Finset.sum_empty, add_zero] at law

theorem w375583 (hR : 1 ≤ E.w492462) {e : ℕ} (he : e ≤ 2 * E.w492462 + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.w884184 P (v924429 E e) (v073241 E e) * Real.log P -
      90 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) ≤ d.deg (E.w915440 e) := by
  have law := w807627 E d (v001272.triv A) (e := e) hR (by omega) le_rfl s (Finset.disjoint_empty_right _)
  simp only [d.w772610, d.w115126, mul_comm (Real.log _) (A.w884184 _ _ _)] at law
  linarith [d.nonpos _ (w807091 (w837720 ℚ (v924429 E e)) (w999643 w515103 (w621608 E)))]

end w982506
end w357961
