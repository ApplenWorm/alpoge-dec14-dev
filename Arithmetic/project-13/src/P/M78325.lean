import P.M36416

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w790156.w178017.w533961
open w357961 w357961.w075803 w357961.w075803.w700974

theorem w326288 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤
    2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have w694113 : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem w093682 : w392624 := by
  intro A d n W
  have hB := W.w886819
  have w426652 : (20 : ℝ) ≤ W.t := by
    have h := hB.w115822.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < W.t := by linarith
  have w747348 : 1 ≤ W.b := by have := hB.w233750; omega
  have hη : v066965 W.t = (W.t ^ 2)⁻¹ := by
    show W.t⁻¹ ^ 2 = _
    rw [inv_pow]
  have w305939 : 0 < v066965 W.t := by rw [hη]; positivity
  have w830093 : v066965 W.t * W.t ^ 2 = 1 := by rw [hη]; field_simp
  have w625558 : (400 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have w552169 : v066965 W.t ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left w625558 w305939.le]
  have w035484 : v066965 W.t < 1 / 4 := by linarith
  have w855689 : (20 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) w747348
    rw [pow_one] at this
    linarith
  have w643698 : 0 < W.t ^ W.b := by linarith
  have hs := w608784 (θ := 1 / 2) (η := v066965 W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    w305939 w035484 w643698
  have hmem := w193655 (θ := 1 / 2) (η := v066965 W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    w305939 w035484 w643698
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := w560388.w480668.w365669 w305939 w035484 hΛ
  have hk : w927159 W.t W.Λ = ∑ l ∈ w757148 (1 / 2) (v066965 W.t) (W.t ^ W.b),
      w080701.lo (v066965 W.t) l ^ 2 * w080701.v489123 (v066965 W.t) := rfl
  have w012985 : w560388.w262536 (v066965 W.t) W.Λ = w560388.w262536 (v066965 W.t)
      (w757148 (1 / 2) (v066965 W.t) (W.t ^ W.b)) := rfl
  rw [← hk] at hs
  replace hX : w927159 W.t W.Λ ≤ w560388.w262536 (v066965 W.t) W.Λ ∧
      w560388.w262536 (v066965 W.t) W.Λ ≤ (1 + v066965 W.t) ^ 2 * w927159 W.t W.Λ := hX
  have w069379 : W.t ^ W.b ≤ ((w682037 W.b W.t : ℕ) : ℝ) := w894491
  have w674931 : ((w682037 W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one w643698.le
  set L := W.t ^ W.b with hL
  set K := w927159 W.t W.Λ with hK
  set X := w560388.w262536 (v066965 W.t) W.Λ with w836095
  set η := v066965 W.t with w978582
  set lam := ((w682037 W.b W.t : ℕ) : ℝ) with w605702
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have w181896 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have w855971 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have w835452 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have w146188 : 0 ≤ lam := by positivity
  have w249061 : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have w415079 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right w415079 K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left w835452 (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (w326288 w305939.le w552169) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul w069379 w069379 w643698.le w146188
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) =
        (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end w439130.E.w790156.w178017.w533961
