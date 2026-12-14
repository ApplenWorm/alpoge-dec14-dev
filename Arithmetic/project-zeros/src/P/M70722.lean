module
public import P.M48164

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w265831
open w883580 w357961 w357961.w080701 w903466

theorem w654986 {w : w883580.w178017} {sc : w816080} {x x' : w.A.M.F} {o : ℝ} (hx : w.v090508 x sc.G sc.G o)
    (hx' : w.v090508 x' sc.G sc.G o) :
    sc.ω.w953472 (1 / sc.T) fun P =>
      dist (w.A.w420401 P (x ⊞₂ x')) (w.A.w420401 P x ⊞₂ w.A.w420401 P x') ≤ 4 * o + 1 / sc.T := by
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w404670 : 0 < sc.T := by linarith
  have w736210 : 0 < sc.G := by linarith
  have hu0 : 0 < 1 / sc.T := by positivity
  have hu1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) w879478
  set S : ℝ := sc.G + 1 with w677583
  have hS0 : 0 < S := by linarith
  have hδ : (0 : ℝ) < 1 / sc.T / 32 := by positivity
  have hS : sc.G + 2 * (1 / sc.T / 32) ≤ S := by rw [w677583]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, w892596⟩ := w.w063073 hx hx' hδ hS hS
  set K : ℝ := 1 / (32 * S * sc.T ^ 2) with w423438
  have hK : 0 < K := by positivity
  have w531659 : (sc.G + sc.G + 2000 * S * (2 * S / (1 / sc.T / 32))) / (K * sc.ω.Λ) ≤ 1 / sc.T := by
    have w113729 : 2 * S / (1 / sc.T / 32) = 64 * S * sc.T := by field_simp; ring
    have hΛ : sc.G ^ 20 * sc.T ^ 20 ≤ sc.ω.Λ := by
      have h1 : sc.G * sc.T ≤ sc.G / sc.e := by
        have := div_le_div_of_nonneg_left w736210.le sc.w126749 sc.w174030
        have h2 : sc.G / (1 / sc.T) = sc.G * sc.T := by field_simp
        linarith
      have h3 := pow_le_pow_left₀ (by positivity) h1 20
      rw [mul_pow] at h3
      exact h3.trans sc.w659948
    have hS2 : S ≤ 2 * sc.G := by rw [w677583]; linarith
    have w746141 : S ^ 2 ≤ (2 * sc.G) ^ 2 := pow_le_pow_left₀ hS0.le hS2 2
    have w626430 : 2 * sc.G ≤ sc.G ^ 3 := by nlinarith
    have hA : 2 * sc.G + 128000 * S ^ 2 * sc.T ≤ 600000 * sc.G ^ 3 := by
      have : S ^ 2 * sc.T ≤ (2 * sc.G) ^ 2 * sc.G := mul_le_mul w746141 w743664 w404670.le (by positivity)
      nlinarith
    have w828013 : sc.T ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ w404670.le w743664 3
    have hB : 32 * S * sc.T ^ 3 ≤ 64 * sc.G ^ 4 := by
      have : S * sc.T ^ 3 ≤ (2 * sc.G) * sc.G ^ 3 := mul_le_mul hS2 w828013 (by positivity) (by positivity)
      nlinarith
    have hC : (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) ≤ 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    have w800085 : (100 : ℝ) ^ 13 ≤ sc.G ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith) 13
    have w787238 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ (by linarith)
    have hD : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) ≤ sc.G ^ 20 * sc.T ^ 20 := by
      have e1 : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) = 38400000 * sc.G ^ 7 := by ring
      have e2 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
      have w616420 : 0 < sc.G ^ 7 := by positivity
      have h4 : 38400000 * sc.G ^ 7 ≤ sc.G ^ 13 * sc.G ^ 7 := by nlinarith
      have h5 : sc.G ^ 20 ≤ sc.G ^ 20 * sc.T ^ 20 := le_mul_of_one_le_right (by positivity) w787238
      rw [e1]; rw [e2] at h5 ⊢; linarith
    rw [w113729, div_le_div_iff₀ (mul_pos hK sc.ω.w077387) w404670, one_mul, w423438, one_div_mul_eq_div,
      le_div_iff₀ (by positivity)]
    have w694113 : (sc.G + sc.G + 2000 * S * (64 * S * sc.T)) * sc.T * (32 * S * sc.T ^ 2) =
        (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) := by ring
    rw [w694113]; linarith
  refine v052466.w953472.mono sc.ω (w892596 sc.ω K hK) w531659 ?_
  rintro P - ⟨h1, -⟩
  have hsq : 8 * S * K = (1 / sc.T / 2) ^ 2 := by rw [w423438]; field_simp; ring
  rw [hsq] at h1
  have w860464 : dist (w.A.w420401 P (y ⊞₂ z)) (w.A.w420401 P y ⊞₂ w.A.w420401 P z) ≤ 1 / sc.T / 2 :=
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h1
  have a1 := w.w429674 P (x ⊞₂ x') (y ⊞₂ z)
  have a2 := w903466.w933315 x x' y z
  have a3 := w903466.w933315 (w.A.w420401 P y) (w.A.w420401 P z) (w.A.w420401 P x) (w.A.w420401 P x')
  have w560602 := w.w429674 P y x
  have w531508 := w.w429674 P z x'
  have t := dist_triangle4 (w.A.w420401 P (x ⊞₂ x')) (w.A.w420401 P (y ⊞₂ z))
    (w.A.w420401 P y ⊞₂ w.A.w420401 P z) (w.A.w420401 P x ⊞₂ w.A.w420401 P x')
  rw [dist_comm x y, dist_comm x' z] at a2
  linarith

end w920300.v359527.w265831
