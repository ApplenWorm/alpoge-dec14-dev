module

public import P.M54562
public import P.M09890
import P.M79814
import P.M87874

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w272062
open v746865 w904492

theorem w549371 {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    w894435 n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have w837062 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have w641148 : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have log : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ 3 * Real.log (2 * H * m) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) w641148 3))
    rw [mul_pow]
    push_cast
    linarith [pow_le_pow_right₀ hm' (show 2 ≤ 3 by norm_num)]
  refine (w818903 hn).trans ((mul_le_mul_of_nonneg_left log (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  ring

theorem w552000 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem w688582 {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    w630835 ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        w630835 (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        w630835 (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 + w630835 (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have w837062 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hj' : (j : ℝ) + 1 ≤ 2 * R := by exact_mod_cast hj
  have w194281 : ∀ n ≤ 4 * (R + 1) ^ 2, w894435 n ≤ 12 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) := fun n hn => by
    exact_mod_cast w549371 hn (Nat.le_add_left 1 R) hH
  have sq : ∀ n : ℕ, n ≤ 10 * R → n ≤ 4 * (R + 1) ^ 2 := fun n hn => by nlinarith
  have m₁ := w194281 ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R)) (by
    rw [Nat.add_sub_cancel_left]
    nlinarith)
  have m₂ := w194281 _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by omega))
  have m₃ := w194281 _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by omega))
  have m₄ := w194281 _ (sq (j + 1 + 1) (by omega))
  have w524508 : (j + 1 + 2 * R) * (2 * R) * Real.log (2 * H) ≤ 8 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) :=
    mul_le_mul (by nlinarith) (Real.log_le_log (by positivity) (by nlinarith)) (Real.log_nonneg (by linarith))
      (by positivity)
  have ev : j * ht p ≤ 2 * (R + 1) * ht p := mul_le_mul_of_nonneg_right (by linarith) (w552000 p)
  simp only [w630835, Real.log_one, Real.log_pow, ← ht.eq_1]
  push_cast
  linarith

variable {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k)

abbrev v035323 (P : Nat.Primes) : Type := {E' : v999155 (A.res P).M k // E.w540751 P E'}

def v929462 (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)

theorem w128280 {C : ℝ} (hC : d.w755707 C) {e : ℕ} (he : e ≤ 2 * E.w492462 + 1) (hR : 1 ≤ E.w492462) :
    ∃ ε, w324360 d (E.w915440 e) (fun P (E' : v035323 E P) => E'.1.w915440 e) ε (2 * v929462 d E C) := by
  obtain ⟨deg, δ, nonneg, sum, w305471⟩ := hC E e he hR
  rw [Finset.sum_neg_distrib] at deg
  refine ⟨δ, w797744 E.tov999155 E.fin e, nonneg, fun s => ?_, fun P E' => ?_⟩
  · rw [v929462]
    linarith [sum s]
  · rw [w919496.w640794, w322504.w217093 (w864523 E P E'.1 E'.2 e), A.w884336]
    linarith [w305471 P E'.1 E'.2, nonneg P]

theorem v141600 (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 :=
  fun h => (hp.map (Int.castRingHom K)).ne_zero_or_ne_zero.elim (· (congrArg Prod.fst h)) (· (congrArg Prod.snd h))

theorem w359437 {P : Nat.Primes} (E' : v035323 E P) : E'.1.w492462 = E.w492462 := by rw [v999155.w492462, E'.2.2.2, v999155.w492462]

def v538031 (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.w492462 + 1) * (2 * v929462 d E C) +
  (104 * (E.w492462 + 1) ^ 2 * Real.log (2 * E.H * (E.w492462 + 1)) + 2 * (E.w492462 + 1) * ht p)

theorem w517507 {C : ℝ} (hC : d.w755707 C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ} (hj : j < 2 * E.w492462) :
    ∃ ε, w324360 d ((E.v565840.v892529 (v385319 p)).step (E.w492462 - j))
      (fun P (E' : v035323 E P) => (E'.1.v565840.v892529 (p.1, p.2)).step (E.w492462 - j)) ε (v538031 d E C p) := by
  have hR : 1 ≤ E.w492462 := by omega
  have hH := w982506.w587268 E hR
  have size : (1 : ℝ) ≤ (2 * E.H) ^ (2 * E.w492462) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have height : (1 : ℝ) ≤ (max p.1.natAbs p.2.natAbs : ℕ) ^ j := one_le_pow₀ (Nat.one_le_cast.2 (by
    rcases hp.ne_zero_or_ne_zero with h | h
    exacts [le_max_of_le_left (Int.natAbs_pos.2 h), le_max_of_le_right (Int.natAbs_pos.2 h)]))
  obtain ⟨_, start⟩ := w128280 d E hC (e := j + 1) (by omega) hR
  obtain ⟨_, middle⟩ := ((start.w427422 _).w373349 _ le_rfl (w596688 (j + 1) (j + 1 + 2 * E.w492462))).v663963 _ size
    (w214082 E (j + 1) _)
  have w286316 := middle.w373349 _ height (w882898 p j)
  rw [v385319, w844250 E.tov999155 E.cast (v141600 ℚ hp) hj]
  refine ⟨_, (w286316.congr fun P E' => ?_).mono ?_⟩
  · have step := w844250 E'.1 E'.2.1 (v141600 _ hp) (j := j) (by rwa [w359437])
    rwa [E'.2.2.2, w359437] at step
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have count : ((j + 1 + 2 * E.w492462 - (j + 1) + 1 : ℕ) : ℝ) = 2 * E.w492462 + 1 := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    rfl
  rw [v538031, count]
  linarith [w688582 hj hH p]

end w272062
end w357961
