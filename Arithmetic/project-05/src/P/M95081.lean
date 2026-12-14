import P.M39848

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.v686540
open w357961 w357961.w560388.w846893 MvPolynomial

variable [v074912]

namespace w304296

theorem w977345 : v023688 0 = 0 := by simp [v023688]

theorem w536627 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    v023688 (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have w239411 : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have w463900 : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : v023688 (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem w283887 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (hL : w885911 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ v074912.sz k ∧ 2 / (v074912.sz k : ℝ) ≤ w164545 k / k ∧ w164545 k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((w889255 (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ w164545 k / k * v074912.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have w809222 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : w164545 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold w164545; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have w777271 : 24 * (k:ℝ) ^ 3 ≤ v074912.sz k := by exact_mod_cast (show 24 * k ^ 3 ≤ v074912.sz k by have := v074912.w641148 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem v604374 {t R J : ℝ} (w513829 : 0 ≤ J) (ht : 1 / R ≤ t) : v023688 0 ≤ (t - 1 / R) * J := by
  rw [w977345]; exact mul_nonneg (by linarith) w513829

theorem v799560 {a τ t e R J : ℝ} (w513829 : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) w513829
  linarith

theorem v150566 {a t R J : ℝ} (ht : t = 1) (w513829 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 w513829
  nlinarith

theorem w040007 {a t R J : ℝ} (ht : t = 1) (w513829 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 w513829
  nlinarith

theorem v865427 {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (w555993 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) w555993 hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem w560602 {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (w555993 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have w157310 : 0 < R := by linarith
  have w632629 : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left w632629 w157310 hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left w632629 (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem v356608 {Q J : ℝ} (w513829 : 0 ≤ J) : Q * v023688 0 ≤ J := by rw [w977345, mul_zero]; exact w513829

theorem v873229 {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (w513829 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem v310244 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (w513829 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have w157310 : 0 < R := by linarith
  have w632629 : 0 ≤ J := by nlinarith
  have w409268 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ w409268 w157310]; nlinarith
  have w860464 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 w632629
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left w632629 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have w911673 : Q * R ≤ J := by nlinarith
  nlinarith

end w304296

end w439130.w949381.v686540
