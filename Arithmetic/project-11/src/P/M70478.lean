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
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem w965530 (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem w882898 (p : ℤ × ℤ) (j : ℕ) :
    w027489 (w781849 (v385319 p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := fun _ i => by
  have h₁ : |(p.1 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have h₂ : |(p.2 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_right _ _
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [w781849, v385319, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow]
  gcongr

theorem w432997 (ν : v001272 A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.v968609 S) :
    d.w733565 ν (w373349 (w271316 p.2 (-p.1) e) S) ≤ d.w733565 ν S - w322504.w553964 S * ht p + 2 * w894435 (2 * e + 1) := by
  obtain ⟨s, hs⟩ := w143628 h.symm.neg_right e
  have div := d.v463046 hS h
  rw [← Int.cast_neg, ← w038242, d.w830389 hS, d.w852024 ν hs hS] at div
  linarith

theorem w778947 (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.v968609 S) :
    d.w907786 S (w781849 p (j + 1)) ≤ j * ht p * w322504.w553964 (w373349 (w781849 p (j + 1)) S) + 2 * w894435 (j + 2) := by
  have pos : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast w991282 h
  have K := d.w843038 hS (pow_pos pos j) (w882898 p j)
  rw [← w110156, d.w830389 hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at K
  rw [ht]
  linarith

def tov298554 (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem w216692 {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : w027489 (tov298554 s R e) 1 := fun i j => by
  rw [tov298554]
  split_ifs
  · exact_mod_cast (abs_pow s _).trans_le (pow_le_one₀ (abs_nonneg s) hs)
  · simp

theorem w454827 {z : A.M.F} {R : ℕ} (hz : w327685 z R) (s : ℚ) (e : ℕ) :
    (w264436 fun j : Fin e => z.step (R - j)).map (tov298554 s R e) ≤ w258429 z R := by
  rintro _ ⟨x, hx, rfl⟩
  refine (w380618 _ _).2 fun i => w893910 fun j => ?_
  rw [tov298554]
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    rcases le_total (j : ℕ) (2 * R) with hj | hj
    · rw [h, Nat.cast_sub hj, show ((2 * R : ℕ) : ℝ) - j - R = R - j by push_cast; ring]
      exact (w380618 _ _).1 hx j
    · rw [h, Nat.sub_eq_zero_of_le hj, Nat.cast_zero, zero_sub, hz.2.1]
      exact v900321 _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem w664649 {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : w781849 (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (w872344 (b / a) R * tov298554 (a / b) R (j + 1)) := by
  ext u i
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have hs : a / b ≠ 0 := div_ne_zero ha hb
  have entry : (w872344 (b / a) R * tov298554 (a / b) R (j + 1)) u i = (a / b) ^ ((i : ℤ) - R) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * R - i, by omega⟩
      (fun l _ hl => by rw [tov298554, ite_eq_right fun e => hl (Fin.ext e), mul_zero]) (by simp),
      w872344, tov298554, ite_eq_left rfl, ← inv_div a b, inv_zpow', ← zpow_natCast, ← zpow_add₀ hs]
    congr 1
    simp only
    omega
  rw [Matrix.smul_apply, entry, smul_eq_mul, mul_assoc, ← zpow_natCast (a / b) R, ← zpow_add₀ hs, add_sub_cancel,
    zpow_natCast, w781849, add_tsub_cancel_right, div_pow, pow_sub₀ _ hb hi]
  ring

theorem w258125 (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.w152852 z)
    (hz : w327685 z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.v968609 S)
    (le : S ≤ w264436 fun i : Fin (j + 1) => z.step (R - i)) :
    d.w907786 S (w781849 p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * w322504.w553964 (w373349 (w781849 p (j + 1)) S) +
      d.w592511 (w258429 z R) (w872344 (p.2 / p.1) R) (w373349 (w781849 p (j + 1)) S) + 3 * w894435 (2 * R + 1 + (j + 1)) := by
  have ha : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have hb : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have hs : |(p.1 / p.2 : ℚ)| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 hb), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le,
      ← Int.natCast_natAbs, ← Int.natCast_natAbs, Nat.cast_le]
    exact h.le
  have inf := d.w418309 (w627020 fin R) hS (t := w872344 (p.2 / p.1) R) (t' := w781849 (v385319 p) (j + 1))
    (mul_ne_zero (pow_ne_zero j hb) (pow_ne_zero R (div_ne_zero ha hb))) (w216692 hs R _)
    ((v146988 _ le).trans (w454827 hz _ _))
    (by rw [← w664649 ha hb, v385319, sub_self, v306500]; exact le_top)
  have log : Real.log |((p.2 ^ j * (p.1 / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have ha' : (p.1 : ℝ) ≠ 0 := by exact_mod_cast ha
    have hb' : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    simp only [w965530 h, Real.log_abs, Real.log_mul (pow_ne_zero j hb') (pow_ne_zero R (div_ne_zero ha' hb')),
      Real.log_pow, Real.log_div ha' hb', Real.log_div hb' ha']
    ring
  rw [log, ← w110156, d.w830389 hS, Fintype.card_fin, Fintype.card_fin] at inf
  linarith

theorem w479522 {k : ℕ} (E : w494126 A k) {v : Fin k} (h : E.w858857 v = 1) (e : ℕ) :
    E.w915440 e ≤ w264436 fun j : Fin e => (E.z v).step (E.R v - j) := by
  refine (iInf_le _ v).trans_eq ?_
  rw [E.cast, ← w479388, h, w593872, w837720, Matrix.map_one _ Int.cast_zero Int.cast_one, v747052.Sub.v117787]

theorem w716618 (R : ℕ) : (2 * R : ℕ) * (5 * w894435 (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : w894435 (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [w894435, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end w668174
end w357961
