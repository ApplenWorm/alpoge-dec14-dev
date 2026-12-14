module

public import P.M61903
public import Mathlib.NumberTheory.Height.NumberField

public section

namespace w387988

open Real Filter Topology Height WeierstrassCurve WeierstrassCurve.Affine

private lemma w559878 (A B : ℤ) (t : ℚ) (v : Fin 2 → ℚ) :
    w026787 A B (t • v) = t ^ 4 • w026787 A B v := by
  ext i; fin_cases i <;> simp [w026787] <;> ring

private lemma w640607 {R : Type} [CommRing R] (A B : ℤ) (u : Fin 2 → ℤ) :
    w026787 A B (fun i ↦ (u i : R)) = fun i ↦ ((w026787 A B u i : ℤ) : R) := by
  ext i; fin_cases i <;> simp [w026787]

private lemma w549696 (w : Fin 2 → ℤ) :
    (((⨆ i, |w i|) : ℤ) : ℝ) = ‖fun i ↦ (w i : ℝ)‖ := by
  have h1 : (⨆ i, |w i|) = max |w 0| |w 1| := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp
    · exact Finite.le_ciSup_of_le 0 le_rfl
    · exact Finite.le_ciSup_of_le 1 le_rfl
  have h2 : ‖fun i ↦ (w i : ℝ)‖ = max |(w 0 : ℝ)| |(w 1 : ℝ)| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp [Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ (w i : ℝ)) 0
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ (w i : ℝ)) 1
  rw [h1, h2]
  push_cast
  rfl

private lemma w489016 (u : Fin 2 → ℤ) (hu : Int.gcd (u 0) (u 1) ≠ 0) :
    logHeight (fun i ↦ (u i : ℚ)) =
      Real.log ‖fun i ↦ (u i : ℝ)‖ - Real.log (Int.gcd (u 0) (u 1)) := by
  set g := Int.gcd (u 0) (u 1)
  have w453817 : 0 < g := Nat.pos_of_ne_zero hu
  set w : Fin 2 → ℤ := fun i ↦ u i / g
  have huw : ∀ i, u i = g * w i := by
    intro i; fin_cases i
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
  have hw1 : Int.gcd (w 0) (w 1) = 1 := Int.gcd_div_gcd_div_gcd w453817
  have w243775 : Finset.univ.gcd w = 1 := by
    have : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [this]
    simp only [Finset.univ_fin2, Finset.gcd_insert, Finset.gcd_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [(normalize_associated (w 1)).gcd_eq_right (w 0), ← Int.coe_gcd, hw1, Nat.cast_one]
  have w281603 : (fun i ↦ (w i : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply, Int.cast_eq_zero] at h0 h1
    rw [h0, h1] at hw1
    simp at hw1
  have hq : (fun i ↦ (u i : ℚ)) = (g : ℚ) • fun i ↦ (w i : ℚ) := by
    ext i; simp [huw i]
  have hr : (fun i ↦ (u i : ℝ)) = (g : ℝ) • fun i ↦ (w i : ℝ) := by
    ext i; simp [huw i]
  have hg0 : (g : ℚ) ≠ 0 := by positivity
  rw [hq, logHeight_smul_eq_logHeight _ hg0,
    show (fun i ↦ (w i : ℚ)) = ((↑) : ℤ → ℚ) ∘ w from rfl,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one w243775, w549696, hr, norm_smul,
    Real.norm_natCast, Real.log_mul (by positivity) (norm_ne_zero_iff.mpr w281603)]
  ring

private lemma w071192 {A B : ℤ} (P : w131508 A B) :
    ∃ (u : Fin 2 → ℤ) (t : ℚ), t ≠ 0 ∧ IsCoprime (u 0) (u 1) ∧
      P.xRep = t • fun i ↦ (u i : ℚ) := by
  cases P with
  | zero =>
    refine ⟨![1, 0], 1, one_ne_zero, by simpa using isCoprime_one_left, ?_⟩
    ext i; fin_cases i <;> simp [Point.xRep]
  | some x y h =>
    refine ⟨![x.num, x.den], (x.den : ℚ)⁻¹, by simp [x.den_nz], ?_, ?_⟩
    · simpa using Rat.isCoprime_num_den x
    · ext i; fin_cases i
      · simp [Point.xRep, inv_mul_eq_div, Rat.num_div_den]
      · simp [Point.xRep, x.den_nz]

private lemma w146000 {A B : ℤ} (hD : w160820 A B ≠ 0) {g : ℕ}
    (hg : (g : ℤ) ∣ 4 * w160820 A B) :
    0 ≤ Real.log g ∧ Real.log g ≤ 8 * w444119 A B := by
  set M : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have w571516 : |(A : ℝ) ^ 3| ≤ M := by
    rw [abs_pow]; exact (le_max_left _ _).trans (le_max_left _ _)
  have w332441 : (B : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have w513829 : w444119 A B = Real.log M := rfl
  have w203211 : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM2
  have w376287 : Real.log ((2 : ℝ) ^ 7) = 7 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have w082549 : Real.log 124 ≤ 7 * Real.log 2 := by
    rw [← w376287]; exact Real.log_le_log (by norm_num) (by norm_num)
  have w229152 : 4 * w160820 A B ≠ 0 := mul_ne_zero (by norm_num) hD
  have w053551 : g ≤ (4 * w160820 A B).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr w229152) (Int.ofNat_dvd_left.mp hg)
  have w939040 : (g : ℝ) ≤ |((4 * w160820 A B : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast w053551
  have w054985 : |((4 * w160820 A B : ℤ) : ℝ)| ≤ 124 * M := by
    have h3 := abs_le.mp w571516
    have hB0 : 0 ≤ (B : ℝ) ^ 2 := sq_nonneg _
    rw [abs_le]
    simp only [w160820]
    push_cast
    constructor <;> nlinarith
  refine ⟨Real.log_natCast_nonneg g, ?_⟩
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero, w513829]
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  · have hle : Real.log g ≤ Real.log (124 * M) :=
      Real.log_le_log (by exact_mod_cast hpos) (w939040.trans w054985)
    rw [Real.log_mul (by norm_num) (by linarith)] at hle
    rw [w513829]
    linarith

private lemma w616889 (hF : w657579) (w635249 : w648901) {C₀ : ℝ}
    (hC₀ : ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
      |Real.log ‖w026787 A B v‖ - 4 * Real.log ‖v‖| ≤ C₀ * w444119 A B)
    {A B : ℤ} (hD : w160820 A B ≠ 0) (P : w131508 A B) :
    |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ (C₀ + 8) * w444119 A B := by
  obtain ⟨u, t, ht, hcop, hP⟩ := w071192 P
  obtain ⟨s, hs, w322482⟩ := hF A B hD P
  have hg1 : Int.gcd (u 0) (u 1) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hu : Int.gcd (u 0) (u 1) ≠ 0 := by omega
  have hgd : (Int.gcd (w026787 A B u 0) (w026787 A B u 1) : ℤ) ∣ 4 * w160820 A B := by
    have h := w635249 A B hD (u 0) (u 1) hcop
    have hu2 : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
    rwa [hu2] at h
  have hg0 : Int.gcd (w026787 A B u 0) (w026787 A B u 1) ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, zero_dvd_iff] at hgd
    exact mul_ne_zero (by norm_num) hD hgd
  have hP' : P.naiveHeight = Real.log ‖fun i ↦ (u i : ℝ)‖ := by
    rw [Point.naiveHeight_eq_logHeight, hP, logHeight_smul_eq_logHeight _ ht,
      w489016 u hu, hg1, Nat.cast_one, Real.log_one, sub_zero]
  have w031260 : (2 • P).naiveHeight = Real.log ‖w026787 A B (fun i ↦ (u i : ℝ))‖ -
      Real.log (Int.gcd (w026787 A B u 0) (w026787 A B u 1)) := by
    rw [Point.naiveHeight_eq_logHeight, w322482, logHeight_smul_eq_logHeight _ hs, hP, w559878,
      logHeight_smul_eq_logHeight _ (pow_ne_zero 4 ht), w640607,
      w489016 _ hg0, w640607]
  have w573381 : (fun i ↦ (u i : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply, Int.cast_eq_zero] at h0 h1
    rw [h0, h1] at hg1
    simp at hg1
  have w463900 := abs_le.mp (hC₀ A B hD _ w573381)
  obtain ⟨w308160, w754594⟩ := w146000 hD hgd
  rw [w031260, hP', abs_le, add_mul]
  constructor <;> linarith

theorem w360877 : w057949 := by
  intro w941772 hF w635249 w098618 A B hD P
  set K := ((w240736 : ℝ) + 8) * w444119 A B with hK
  have w424931 : ∀ Q : w131508 A B, |(2 • Q).naiveHeight - 4 * Q.naiveHeight| ≤ K :=
    fun Q ↦ w616889 hF w635249 w098618 hD Q
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (w424931 0)
  have hb : ∀ m : ℕ, |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight| ≤
      K / 3 * (1 - 1 / 4 ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have w387345 : (2 ^ (m + 1)) • P = 2 • ((2 ^ m) • P) := by rw [pow_succ', mul_smul]
      have h4 : (0 : ℝ) < 4 ^ m := by positivity
      have hdiff : ((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) -
          ((2 ^ m) • P).naiveHeight / 4 ^ m =
          ((2 • ((2 ^ m) • P)).naiveHeight - 4 * ((2 ^ m) • P).naiveHeight) /
            4 ^ (m + 1) := by
        rw [w387345]; field_simp; ring
      have hq : |((2 • ((2 ^ m) • P)).naiveHeight - 4 * ((2 ^ m) • P).naiveHeight) /
          4 ^ (m + 1)| ≤ K / 4 ^ (m + 1) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (m + 1))]
        exact div_le_div_of_nonneg_right (w424931 _) (by positivity)
      calc |((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) - P.naiveHeight|
          ≤ |((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) -
              ((2 ^ m) • P).naiveHeight / 4 ^ m| +
            |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight| := abs_sub_le _ _ _
        _ ≤ K / 4 ^ (m + 1) + K / 3 * (1 - 1 / 4 ^ m) := by rw [hdiff]; exact add_le_add hq ih
        _ = K / 3 * (1 - 1 / 4 ^ (m + 1)) := by rw [pow_succ]; field_simp; ring
  have ht : Tendsto (fun m : ℕ ↦ |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight|) atTop
      (𝓝 |w633609 P - P.naiveHeight|) := ((w941772 A B hD P).sub_const _).abs
  have hfin : |w633609 P - P.naiveHeight| ≤ K / 3 :=
    le_of_tendsto' ht fun m ↦
      (hb m).trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  have w147580 : (w240736 : ℝ) = 15 := by norm_num [w240736]
  have w376869 : (w004530 : ℝ) = 8 := by norm_num [w004530]
  rw [hK, w147580] at hfin hK0
  rw [w376869]
  have w513829 : 0 ≤ w444119 A B := by linarith
  linarith

end w387988
