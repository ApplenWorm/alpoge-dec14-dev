module
public import P.M07785
public import P.M22145
import P.M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w668174
open v746865 w904492 v747052.Sub
variable {A : v746865} (d : v622112 A) {p : ℤ × ℤ}

theorem w991282 (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra
  exact not_isCoprime_zero_zero (by rwa [show p.1 = 0 by omega, show p.2 = 0 by omega] at h)

theorem w965530 (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem w882898 (p : ℤ × ℤ) (j : ℕ) :
    w027489 (w781849 (v385319 p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := by
  intro _ i
  have le : ∀ x : ℤ, x.natAbs ≤ max p.1.natAbs p.2.natAbs → |(x : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) :=
    fun x hx => by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hx
  simp only [w781849, v385319, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow, Nat.add_sub_cancel]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_left _ _)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_right _ _)) _) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)]

theorem w432997 (ν : v001272 A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.v968609 S) :
    d.w733565 ν (w373349 (w271316 p.2 (-p.1) e) S) ≤ d.w733565 ν S - w322504.w553964 S * ht p + 2 * w894435 (2 * e + 1) := by
  obtain ⟨s, hs⟩ := w143628 h.symm.neg_right e
  have split := d.w852024 ν hs hS
  have low := d.v463046 hS h
  rw [← Int.cast_neg, ← w038242, d.w830389 hS] at low
  linarith

theorem w778947 (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.v968609 S) :
    d.w907786 S (w781849 p (j + 1)) ≤ j * ht p * w322504.w553964 (w373349 (w781849 p (j + 1)) S) + 2 * w894435 (j + 2) := by
  have pos : (0 : ℝ) < ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j := pow_pos (by exact_mod_cast w991282 h) _
  have up := d.w843038 hS pos (w882898 p j)
  rw [← w110156, d.w830389 hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at up
  rw [ht]
  linarith

def tov298554 (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem w216692 {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : w027489 (tov298554 s R e) 1 := by
  have hs' : |(s : ℝ)| ≤ 1 := by rw [← Rat.cast_abs]; exact_mod_cast hs
  intro i j
  simp only [tov298554]
  split_ifs
  · rw [Rat.cast_pow, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hs'
  · simp

theorem w454827 {z : A.M.F} {R : ℕ} (hz : w327685 z R) (s : ℚ) (e : ℕ) :
    (w264436 fun j : Fin e => z.step (R - j)).map (tov298554 s R e) ≤ w258429 z R := by
  refine v747052.Sub.w432579.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [w904492.w380618] at hx
  refine (w904492.w380618 _ _).2 fun i => w893910 fun j => ?_
  simp only [tov298554]
  split_ifs with hij
  · refine Submodule.smul_mem _ _ ?_
    by_cases hj : (j : ℕ) ≤ 2 * R
    · have : ((i : ℕ) : ℝ) - R = R - (j : ℕ) := by
        rw [hij, Nat.cast_sub hj]
        push_cast
        ring
      rw [this]
      exact hx j
    · have : (i : ℕ) = 0 := by omega
      rw [this, Nat.cast_zero, zero_sub, hz.2.1]
      exact v747052.Sub.v900321 _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem w664649 {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : w781849 (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (w872344 (b / a) R * tov298554 (a / b) R (j + 1)) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  ext _ k
  have hk : (k : ℕ) ≤ j := Nat.lt_succ_iff.1 k.2
  simp only [w781849, Matrix.smul_apply, Matrix.mul_apply, w872344, tov298554, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single ⟨2 * R - k, by omega⟩ (fun i _ hi => by simp only [ne_eq, Fin.ext_iff] at hi; simp [hi])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  have lhs : a ^ (k : ℕ) * b ^ (j - k) = b ^ j * (a / b) ^ (k : ℕ) := by
    rw [div_pow, show b ^ j = b ^ (k : ℕ) * b ^ (j - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    field_simp
  rw [Nat.add_sub_cancel, lhs, ← inv_div a b, inv_zpow', ← zpow_natCast (a / b) R, ← zpow_natCast (a / b) (k - 2 * R),
    ← zpow_natCast (a / b) k, mul_assoc, ← zpow_add₀ hx, ← zpow_add₀ hx]
  congr 2
  omega

theorem w258125 (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.w152852 z)
    (hz : w327685 z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.v968609 S)
    (le : S ≤ w264436 fun i : Fin (j + 1) => z.step (R - i)) :
    d.w907786 S (w781849 p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * w322504.w553964 (w373349 (w781849 p (j + 1)) S) +
      d.w592511 (w258429 z R) (w872344 (p.2 / p.1) R) (w373349 (w781849 p (j + 1)) S) + 3 * w894435 (2 * R + 1 + (j + 1)) := by
  have h₂ : p.2 ≠ 0 := fun e => by rw [e] at h; simp at h
  have a0 : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have w277002 : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₂
  have small : |(p.1 : ℚ) / p.2| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 w277002), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs,
      Int.abs_eq_natAbs]
    exact_mod_cast h.le
  have q0 : (p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ w277002) (pow_ne_zero _ (div_ne_zero a0 w277002))
  have up := d.w418309 (t := w872344 ((p.2 : ℚ) / p.1) R) (t' := w781849 (v385319 p) (j + 1)) (w627020 fin R)
    hS q0 (w216692 small R (j + 1)) ((v747052.Sub.v146988 _ le).trans (w454827 hz _ _))
    (by rw [show v385319 p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl, w664649 a0 w277002, sub_self, v747052.Sub.v306500]; exact le_top)
  rw [← w110156, d.w830389 hS, Fintype.card_fin, Fintype.card_fin] at up
  have w463900 : Real.log |(((p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have a1 : |(p.1 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₀)
    have w747348 : |(p.2 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₂)
    rw [w965530 h]
    push_cast
    rw [abs_mul, abs_pow, abs_pow, abs_div, abs_div, Real.log_mul (pow_ne_zero _ w747348) (pow_ne_zero _ (div_ne_zero a1 w747348)),
      Real.log_pow, Real.log_pow, Real.log_div a1 w747348, Real.log_div w747348 a1]
    ring
  rw [w463900] at up
  linarith

theorem w479522 {k : ℕ} (E : w494126 A k) {v : Fin k} (h : E.w858857 v = 1) (e : ℕ) :
    E.w915440 e ≤ w264436 fun j : Fin e => (E.z v).step (E.R v - j) := by
  have hg : E.g v = 1 := by rw [E.cast v, h, w837720, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
  refine (iInf_le _ v).trans ?_
  rw [hg, w593872, v747052.Sub.v117787]

theorem w716618 (R : ℕ) : (2 * R : ℕ) * (5 * w894435 (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [w894435]
  have w588463 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have w702372 : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have w763331 : 0 ≤ Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith)
  have w129794 : Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) ≤ 4 * Real.log (2 * R) := by
    rw [show (4 : ℝ) * Real.log (2 * R) = Real.log ((2 * R) ^ 4) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith [mul_le_mul w588463 w588463 zero_le_one (by linarith : (0 : ℝ) ≤ R)]
  simp only [w894435]
  push_cast at w763331 w129794 ⊢
  nlinarith [mul_le_mul_of_nonneg_left w129794 (by positivity : (0 : ℝ) ≤ 10 * R * (4 * R + 1)),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ R - 1) (by linarith : (0 : ℝ) ≤ R)) w702372]

end w668174
end w357961
