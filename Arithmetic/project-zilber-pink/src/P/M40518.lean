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
  unfold w194281 w894435
  rw [Real.log_pow]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w837062 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have w907243 : (R : ℝ) ≤ m := by exact_mod_cast hR
  have w681963 : ((e - 1 : ℕ) : ℝ) ≤ 3 * m := by exact_mod_cast (show e - 1 ≤ 3 * m by omega)
  set n := e + 2 * (2 * R)
  have hn : (n : ℝ) ≤ 7 * m := by exact_mod_cast (show n ≤ 7 * m by omega)
  set L := Real.log (2 * H * m)
  have h0 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have w021917 : Real.log (2 * (H : ℝ)) ≤ L := Real.log_le_log (by linarith) (by nlinarith)
  have h4 : Real.log (2 * n) ≤ 4 * L := by
    rw [show 4 * L = Real.log ((2 * H * m) ^ 4) by rw [Real.log_pow]; norm_num; rfl]
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, mul_zero, Real.log_zero]; exact Real.log_nonneg
        (one_le_pow₀ (by nlinarith))
    apply Real.log_le_log (by positivity)
    nlinarith [le_self_pow₀ hm' (show 4 ≠ 0 by norm_num),
      pow_le_pow_left₀ (by positivity) (show 2 * (m : ℝ) ≤ 2 * H * m by nlinarith) 4]
  have h1 := mul_le_mul (by linarith : 2 * (R : ℝ) ≤ 2 * m) (mul_le_mul w681963 w021917 h0 (by positivity))
    (by positivity) (by positivity)
  have h3 := (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ 4 * L))
  have h5 : (m : ℝ) * L ≤ m ^ 2 * L := mul_le_mul_of_nonneg_right (by nlinarith) (h0.trans w021917)
  push_cast at h1 ⊢
  nlinarith

variable {A : v746865} {k : ℕ} (E : w494126 A k)

abbrev v073241 (e : ℕ) : A.M.Sub (Fin e ⊕ w775258 E.R) := w550236 ⊤ (lam E.z E.R)
abbrev v924429 (e : ℕ) : Matrix (w775258 E.R) (Fin e ⊕ w775258 E.R) ℤ := v388986 (co E.w858857 E.R e)

theorem w782483 (e : ℕ) : E.w915440 e = (lam E.z E.R).v663963 (w837720 ℚ (co E.w858857 E.R e)) :=
    w344192 E.tov999155 E.cast E.one e

theorem w774523 {P : Nat.Primes} {E' : v999155 (A.res P).M k} (h : E.w540751 P E') (e : ℕ) :
    E'.w915440 e = (A.red P (lam E.z E.R)).v663963 (w837720 _ (co E.w858857 E.R e)) := by
  obtain ⟨hg, hz, hR⟩ := h
  rw [w344192 E' hg E.one e, w169860, show E'.z = _ from funext hz, hR]

theorem w864523 {P : Nat.Primes} {E' : v999155 (A.res P).M k} (h : E.w540751 P E') (e : ℕ) :
    A.red P (E.w915440 e) ≤ E'.w915440 e := by
  have key := w675803 P (co E.w858857 E.R e) ⊤ (lam E.z E.R)
  rw [top_inf_eq, ← w782483] at key
  exact (w774523 E h e).symm ▸ key.trans inf_le_right

variable (d : v622112 A)

include d in
theorem w813951 {P : Nat.Primes} {E' : v999155 (A.res P).M k} (h : E.w540751 P E') (e : ℕ) :
    w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) ≤ A.w884184 P (v924429 E e) (v073241 E e) := by
  rw [w774523 E h, w782483]
  exact w869948 _ d (w621608 E) P

theorem w807627 (ν : v001272 A) {e m : ℕ} (hR : 1 ≤ E.w492462) (he : e ≤ 3 * m) (hm : E.w492462 ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.w664959 ν (E.z v) - d.w733565 ν (w373349 (v924429 E e) (v073241 E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ
        (v924429 E e) (v073241 E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.w733565 ν (E.w915440 e) := by
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast w587268 E hR
  have key := w800544 (co E.w858857 E.R e) d ν (w621608 E)
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * E.H)) (w111518 E e) s hs
  rw [w426952, ← w782483, Fintype.card_fin, w160833] at key
  have := w716618 (R := ∑ v, E.R v) (H := E.H) he hm (hR.trans hm) (by exact_mod_cast hH)
  dsimp only [v924429, v073241]
  linarith

theorem w833699 (ν : v001272 A) {e : ℕ} (he : 2 * E.w492462 ≤ e) :
    ∑ v, -d.w664959 ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.w733565 ν (E.w915440 e) := by
  rcases Nat.eq_zero_or_pos E.w492462 with h0 | hR
  ·
    have w605702 : lam E.z E.R = ⊤ := by
      have : IsEmpty (w775258 E.R) := ⟨fun ⟨v, j⟩ => by
        have := j.isLt; have := Finset.sum_eq_zero_iff.mp h0 v (Finset.mem_univ v); omega⟩
      exact (congrArg w904492.w264436 (funext isEmptyElim : _ = fun _ => ⊤)).trans w904492.w800802
    have hs := w426952 E d ν
    rw [w605702, d.w780555] at hs
    rw [w782483, w605702, v747052.Sub.v726718, d.w780555, ← hs]
    have := Real.log_natCast_nonneg (2 * E.H * e)
    push_cast at this
    nlinarith [sq_nonneg (e : ℝ)]
  have w102701 : w373349 (v924429 E e) (v073241 E e) = ⊤ := by
    change v747052.Sub.map (w837720 ℚ (v388986 _)) _ = ⊤
    rw [w464356]
    exact w030946 _ _ (w027688 E.tov999155 E.cast E.one he)
  have key := w807627 E d ν (e := e) (m := e) hR
      (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
  rw [w102701, d.w780555, Finset.sum_empty] at key
  linarith

theorem w375583 (hR : 1 ≤ E.w492462) {e : ℕ} (he : e ≤ 2 * E.w492462 + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.w884184 P (v924429 E e) (v073241 E e) * Real.log P -
      90 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) ≤ d.deg (E.w915440 e) := by
  have key := w807627 E d (v001272.triv A) (e := e) (m := E.w492462) hR (by omega) le_rfl s
    (Finset.disjoint_empty_right s)
  simp only [d.w772610, d.w115126, mul_comm (Real.log _) (A.w884184 _ _ _)] at key
  have w102701 : d.deg (w373349 (v924429 E e) (v073241 E e)) ≤ 0 :=
    d.nonpos _ (w807091 _ (w999643 w515103 (w621608 E)))
  linarith

end w982506
end w357961
