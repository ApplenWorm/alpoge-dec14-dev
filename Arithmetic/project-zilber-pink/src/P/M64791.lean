module
public import P.M98009
public import P.M06269
public import P.M89851

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w080701.w714229

variable {p : ℕ} [Fact p.Prime]

theorem w913978 (N : Finset (OnePoint (ZMod p))) (n : ℕ) (ω : ℝ≥0) :
    w964486 N ((p : ℝ≥0) ^ n * ω) = (p : ℝ≥0) ^ n * w964486 N ω := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    have h := (w605177 N (fun _ => (p : ℝ≥0) ^ n * ω)).1
    rw [pow_succ', mul_assoc]
    rw [show w964486 N ((p : ℝ≥0) * ((p : ℝ≥0) ^ n * ω)) = (p : ℝ≥0) * w964486 N ((p : ℝ≥0) ^ n * ω) from h, ih,
      mul_assoc]

theorem w377590 (N : Finset (OnePoint (ZMod p))) (i : ℤ) (ω : ℝ≥0) :
    w964486 N ((p : ℝ≥0) ^ i * ω) = (p : ℝ≥0) ^ i * w964486 N ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using w913978 N n ω
  · have h := w913978 N n ((p : ℝ≥0) ^ (-(n : ℤ)) * ω)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul] at h
    rw [h, ← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul]

theorem w304574 (hp : 7 ≤ p) {ω : ℝ≥0} {i : ℤ} (h₁ : 2 * (p : ℝ) ^ i < 3 * ω)
    (h₂ : 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i) :
    (w964486 (w070878 p) ω : ℝ) ≤ 3 * ω - 2 * (p : ℝ) ^ i ∧ (w964486 (w070878 p) ω : ℝ) ≤ 4 * (p : ℝ) ^ i - 3 * ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : (0 : ℝ) < (p : ℝ) ^ i := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) i
  set ω' : ℝ≥0 := ((p : ℝ≥0) ^ i)⁻¹ * ω with w399353
  have hω : ω = (p : ℝ≥0) ^ i * ω' := by
    rw [w399353, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero i hp0), one_mul]
  have w201974 : (ω' : ℝ) = (ω : ℝ) / (p : ℝ) ^ i := by
    rw [w399353, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_zpow, NNReal.coe_natCast, inv_mul_eq_div]
  have hd : (w964486 (w070878 p) ω : ℝ) = (p : ℝ) ^ i * w964486 (w070878 p) ω' := by
    conv_lhs => rw [hω]
    rw [w377590, NNReal.coe_mul, NNReal.coe_zpow, NNReal.coe_natCast]
  have e1 : (p : ℝ) ^ i * (ω' : ℝ) = ω := by rw [w201974]; field_simp
  have w860464 : 2 < 3 * (ω' : ℝ) := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have h2' : 3 * (ω' : ℝ) < 4 := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have hw := (w714229.w599225 hp w860464 h2' OnePoint.infty).1
  constructor
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_left (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_right (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith

theorem w227549 (hp : 7 ≤ p) {η l μ : ℝ} (w458178 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hlo : 1 ≤ lo η l) (hhi : v579514 η l ≤ p) (hμ1 : 1 ≤ μ) (hμp : μ < p) (hμ : μ ∉ w247121 η l) {ω : ℝ≥0}
    (w472615 : μ * ω ≤ l) : μ * ((3 * ω + w964486 (w070878 p) ω) / 2) ≤ l * (2 - η / 2) := by
  have w888618 : lo η l = l * (1 - η / 4) := rfl
  have w168975 : v579514 η l = l * (1 + η / 2) := rfl
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hw : ∃ i : ℤ, 2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i
  · obtain ⟨i, h₁, h₂⟩ := hw
    obtain ⟨d1, d2⟩ := w304574 hp h₁ h₂
    have m1 := mul_le_mul_of_nonneg_left d1 hμ0
    have w066881 := mul_le_mul_of_nonneg_left d2 hμ0
    have A : μ * ((3 * ω + w964486 (w070878 p) ω) / 2) ≤ 3 * l - μ * (p : ℝ) ^ i := by nlinarith
    have B : μ * ((3 * ω + w964486 (w070878 p) ω) / 2) ≤ 2 * (μ * (p : ℝ) ^ i) := by nlinarith
    by_contra hcon
    push_neg at hcon
    have hlt : μ * (p : ℝ) ^ i < v579514 η l := by rw [w168975]; linarith
    have hgt : lo η l < μ * (p : ℝ) ^ i := by rw [w888618]; linarith
    rcases lt_trichotomy i 0 with w802658 | rfl | w802658
    · have h3 : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp1 (by omega)
      have h4 : (p : ℝ) * (p : ℝ) ^ (-1 : ℤ) = 1 := by
        rw [zpow_neg_one, mul_inv_cancel₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      have w911673 : μ * (p : ℝ) ^ (-1 : ℤ) < 1 := by
        have hq : (0 : ℝ) < (p : ℝ) ^ (-1 : ℤ) := zpow_pos (by linarith) _
        nlinarith
      linarith
    · simp only [zpow_zero, mul_one] at hlt hgt
      exact hμ ⟨hgt, hlt⟩
    · have h3 : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ hp1 (by omega)
      rw [zpow_one] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      nlinarith
  · push_neg at hw
    have h5 := w244521 (w070878 p) ω (w296191 hp) (fun i h => not_lt.2 (hw i h.1) h.2)
    have w095809 : 5 * (w964486 (w070878 p) ω : ℝ) ≤ 3 * ω := by exact_mod_cast h5
    have m := mul_le_mul_of_nonneg_left w095809 hμ0
    have m' := mul_le_mul_of_nonneg_left hη hl.le
    nlinarith

theorem w509148 (hp : 7 ≤ p) {η l μ : ℝ} (w458178 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hμ : μ ∈ w247121 η l) {ω : ℝ≥0} (hω : μ * ω = l) :
    μ * ((3 * ω + w964486 (w070878 p) ω) / 2) = min (3 * l - μ) (2 * μ) ∧ ∀ s, v054334 (w070878 p) ω s = s := by
  obtain ⟨h1, h2⟩ := hμ
  have w888618 : lo η l = l * (1 - η / 4) := rfl
  have w168975 : v579514 η l = l * (1 + η / 2) := rfl
  rw [w888618] at h1
  rw [w168975] at h2
  have hμ0 : 0 < μ := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left hη hl.le
  have w247127 : 2 < 3 * (ω : ℝ) := by nlinarith
  have w187560 : 3 * (ω : ℝ) < 4 := by nlinarith
  have hw := (w714229.w599225 hp w247127 w187560 OnePoint.infty).1
  refine ⟨?_, fun s => (w714229.w599225 hp w247127 w187560 s).2⟩
  rw [hw]
  rcases le_total (3 * (ω : ℝ) - 2) (4 - 3 * ω) with h | h
  · rw [min_eq_left h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_left (by nlinarith)]
    linear_combination 3 * hω
  · rw [min_eq_right h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_right (by nlinarith)]
    ring

end w883580
