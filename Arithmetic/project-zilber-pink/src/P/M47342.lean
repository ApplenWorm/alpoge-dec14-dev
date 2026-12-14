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
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ Real.log ((2 * m) ^ 3) :=
    Real.log_le_log (by positivity) (by push_cast; nlinarith)
  have h2 : Real.log (2 * m) ≤ Real.log (2 * H * m) :=
    Real.log_le_log (by positivity) (by nlinarith [(by exact_mod_cast hH : (1 : ℝ) ≤ H)])
  rw [Real.log_pow] at h1
  refine (w818903 hn).trans ?_
  unfold w894435
  push_cast at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (m : ℝ))]
theorem w552000 (p : ℤ × ℤ) : 0 ≤ ht p := by
  exact Real.log_natCast_nonneg _
theorem w688582 {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    w630835 ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        w630835 (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        w630835 (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 +
        w630835 (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have key := fun n (hn : n ≤ 4 * (R + 1) ^ 2) => w549371 hn (by omega) hH
  have e1 := key ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R))
    (by rw [Nat.add_sub_cancel_left]; nlinarith)
  have e2 := key (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by nlinarith)
  have w694113 := key (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by nlinarith)
  have w033666 := key (j + 1 + 1) (by nlinarith)
  have w774704 := w552000 p
  have w837062 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have w308160 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have w239942 : Real.log (2 * H) ≤ Real.log (2 * H * ((R : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hc : ((j + 1 + 2 * R : ℕ) : ℝ) * (2 * R) ≤ 8 * ((R : ℝ) + 1) ^ 2 := by
    exact_mod_cast (by nlinarith : (j + 1 + 2 * R) * (2 * R) ≤ 8 * (R + 1) ^ 2)
  have t2 := mul_le_mul hc w239942 w308160 (by positivity)
  have w748634 := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ 2 * (R + 1)) :
    (j : ℝ) ≤ 2 * ((R : ℝ) + 1)) w774704
  simp only [w630835, Real.log_one, mul_zero, zero_add, Nat.cast_pow, Real.log_pow, Nat.cast_one,
    one_mul]
  unfold ht at w774704 w748634 ⊢
  push_cast at e1 e2 w694113 w033666 hc t2 w748634 w774704 ⊢
  nlinarith
variable {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k)

abbrev v035323 (P : Nat.Primes) : Type := {E' : v999155 (A.res P).M k // E.w540751 P E'}

def v929462 (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)

theorem w128280 {C : ℝ} (hC : d.w755707 C) {e : ℕ} (he : e ≤ 2 * E.w492462 + 1) (hR : 1 ≤ E.w492462) :
    ∃ ε, w324360 d (E.w915440 e) (fun P (E' : v035323 E P) => E'.1.w915440 e) ε (2 * v929462 d E C) := by
  obtain ⟨w795580, δ, w522544, w006139, hδ⟩ := hC E e he hR
  refine ⟨δ, w797744 E.tov999155 E.fin e, w522544, fun s => ?_, fun P E' => ?_⟩
  · have := w006139 s
    rw [Finset.sum_neg_distrib] at w795580
    unfold v929462
    linarith
  · have le := w864523 E P E'.1 E'.2 e
    simp only [w919496.v560712, w322504.w230914, sup_eq_right.2 le, inf_eq_left.2 le, A.w884336]
    linarith [hδ P E'.1 E'.2, w522544 P]
theorem v141600 (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  simp only [Prod.mk_eq_zero] at h
  obtain ⟨a, b, hab⟩ := hp
  simpa [h] using congrArg (Int.cast : ℤ → K) hab
theorem w359437 {P : Nat.Primes} (E' : v035323 E P) : E'.1.w492462 = E.w492462 := by
  simp only [w904492.v999155.w492462, E'.2.2.2]
def v538031 (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.w492462 + 1) * (2 * v929462 d E C) +
  (104 * (E.w492462 + 1) ^ 2 * Real.log (2 * E.H * (E.w492462 + 1)) + 2 * (E.w492462 + 1) * ht p)

theorem w517507 {C : ℝ} (hC : d.w755707 C) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) {j : ℕ}
    (hj : j < 2 * E.w492462) :
    ∃ ε, w324360 d ((E.v565840.v892529 (v385319 p)).step (E.w492462 - j))
      (fun P (E' : v035323 E P) => (E'.1.v565840.v892529 (p.1, p.2)).step (E.w492462 - j)) ε (v538031 d E C p) := by
  have hR : 1 ≤ E.w492462 := by omega
  have hH := w982506.w587268 E hR
  have hM : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j :=
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => by
      simp_all [not_isCoprime_zero_zero]))
  obtain ⟨ε, h0⟩ := w128280 d E hC (e := j + 1) (by omega) hR
  obtain ⟨ε', h2⟩ := ((h0.w427422 _).w373349 (w017790 (j + 1) (j + 1 + 2 * E.w492462)) le_rfl
    (w596688 _ _)).v663963 (w165934 (w274163 E.w858857 E.R) (j + 1) (j + 1 + 2 * E.w492462))
    (one_le_pow₀ (by norm_cast; omega)) (w214082 E _ _)
  have L := w688582 hj hH p
  rw [show v385319 p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl,
    w844250 E.tov999155 E.cast (w272062.v141600 ℚ hp) hj]
  refine ⟨_, ((h2.w373349 (w781849 p (j + 1)) hM (w882898 p j)).mono ?_).congr fun P E' => ?_⟩
  · simp only [v538031, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      Nat.add_sub_cancel_left] at L ⊢
    push_cast at L ⊢
    linarith
  · have w181890 := w359437 E E'
    have := w844250 E'.1 E'.2.1 (w272062.v141600 _ hp) (w181890 ▸ hj)
    rw [E'.2.2.2, w181890] at this
    exact this
end w272062
end w357961
