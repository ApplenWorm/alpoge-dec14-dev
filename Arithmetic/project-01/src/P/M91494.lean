import P.M37230
import P.M50505
import P.M01568

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField Module w439130.v896959 w439130.F

namespace w568884

theorem w730899 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : w009707 G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [w009707, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm w713276
    have w795580 : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply w713276
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

theorem w900382 (s : ℤ) : Real.log |(s : ℝ)| ≤ v023688 s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [v023688]
  · have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
    rw [v023688, max_eq_right this]

theorem w269138 {s : ℤ} (hs : s ≠ 0) : v023688 s = Real.log |(s : ℝ)| := by
  have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
  rw [v023688, max_eq_right this]

theorem w117033 (d q r : ℕ) : ∃ P M : ℝ,
    (w316249 d q r : ℝ) = P + M + w859182 d ∧
    2 * q * (d + q + 1) + q + 1 + 3 * (d + q + 1) + 1 ≤ P ∧
    (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤ P ∧
    (d : ℝ) ≤ M ∧ (d : ℝ) * r ≤ M ∧ (d : ℝ) * r ^ 4 ≤ M := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ha : (1 : ℝ) ≤ q + 1 := by linarith
  have hb : (1 : ℝ) ≤ d + q + 2 := by linarith
  have hab : (0 : ℝ) ≤ (q + 1) ^ 3 * (d + q + 2) := by positivity
  have w911673 : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  have h5 : (q + 1 : ℝ) ^ 3 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb hab
    nlinarith
  have h1 : 8 * (q : ℝ) ^ 2 + 1 ≤ 8 * (q + 1) ^ 2 := by nlinarith
  have h2 : 2 * (q : ℝ) * (d + q + 1) + q + 1 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have h3 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) ≤ 8 * (q + 1) ^ 2 * (2 * (q + 1) * (d + q + 2)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h7 : (q + 1 : ℝ) ^ 2 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) :=
    mul_le_mul_of_nonneg_right w911673 (by positivity)
  have w376869 : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 2 * (d + q + 2) := le_mul_of_one_le_right (by positivity) hb
  have w004267 : (1 : ℝ) ≤ (q + 1) ^ 2 := one_le_pow₀ ha
  have w754179 : (d + q + 2 : ℝ) ≤ (q + 1) * (d + q + 2) := le_mul_of_one_le_left (by positivity) ha
  have w206190 : (q + 1 : ℝ) * (d + q + 2) ≤ (q + 1) ^ 2 * (d + q + 2) := by
    have : (q + 1 : ℝ) ≤ (q + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have w460004 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤
      100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2 := by
    have : 8 * (q + 1 : ℝ) ^ 2 * (2 * (q + 1) * (d + q + 2)) = 16 * ((q + 1) ^ 3 * (d + q + 2)) := by ring
    nlinarith
  have w807921 : (r : ℝ) ≤ (r + 1) ^ 4 := by
    have h2 : (r + 1 : ℝ) ≤ (r + 1) ^ 4 := by
      calc (r + 1 : ℝ) = (r + 1) ^ 1 := (pow_one _).symm
        _ ≤ (r + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have w176271 : (r : ℝ) ^ 4 ≤ (r + 1) ^ 4 := pow_le_pow_left₀ hr (by linarith) 4
  have hr1 : (1 : ℝ) ≤ (r + 1) ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2, 100 * (d : ℝ) * ((r : ℝ) + 1) ^ 4, ?_, ?_, w460004, ?_, ?_,
    ?_⟩
  · unfold w316249
    push_cast
    ring
  · nlinarith [mul_nonneg hq hd, mul_nonneg hq hq]
  · nlinarith [mul_le_mul_of_nonneg_left hr1 hd]
  · nlinarith [mul_le_mul_of_nonneg_left w807921 hd]
  · nlinarith [mul_le_mul_of_nonneg_left w176271 hd]

end w568884

open w568884 in
theorem w020128 : w568884 := by
  intro F _ _ q r G B a b R hq hr hB hR hh
  obtain ⟨P, M, hc, hP1, w460004, w646646, hM1, w627551⟩ := w117033 (finrank ℚ F) q r
  have hL : 1 ≤ w627752 F := w116434
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hbc : (0 : ℝ) ≤ w859182 (finrank ℚ F) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by linarith
  have w516914 : (0 : ℝ) ≤ q * (finrank ℚ F + q + 1) := mul_nonneg w190203 hn.le
  have w968002 : (0 : ℝ) ≤ q ^ 2 * B := mul_nonneg (sq_nonneg _) hB
  have w718289 : (0 : ℝ) ≤ finrank ℚ F * w627752 F := mul_nonneg hd (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have w506211 : Real.log (2 * (finrank ℚ F + q + 1)) ≤ 2 * (finrank ℚ F + q + 1) :=
    Real.log_le_self (by linarith)
  have w555781 : Real.log (finrank ℚ F + q + 1) ≤ finrank ℚ F + q + 1 := Real.log_le_self hn.le
  have w142431 : Real.log (q + 1) ≤ q + 1 := Real.log_le_self (by linarith)
  have hE : (q : ℝ) * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) ≤
      2 * q * (finrank ℚ F + q + 1) + q + 1 := by
    have := mul_le_mul_of_nonneg_left w506211 w190203
    linarith
  have w536415 : (8 * (q : ℝ) ^ 2 + 1) * B ≤ (w316249 (finrank ℚ F) q r : ℝ) * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    rw [hc]
    have : (0 : ℝ) ≤ (8 * q ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q) := by positivity
    linarith
  have ho : (w316249 (finrank ℚ F) q r : ℝ) * (w627752 F + B) =
      P * w627752 F + M * w627752 F + w859182 (finrank ℚ F) * w627752 F + (w316249 (finrank ℚ F) q r : ℝ) * B := by
    rw [hc]; ring
  have hPL : P ≤ P * w627752 F := le_mul_of_one_le_right hP0 hL
  have hML : (finrank ℚ F : ℝ) * w627752 F ≤ M * w627752 F := mul_le_mul_of_nonneg_right w646646 (by linarith)
  have w057649 : (finrank ℚ F : ℝ) * r * w627752 F ≤ M * w627752 F := mul_le_mul_of_nonneg_right hM1 (by linarith)
  have w751528 : (finrank ℚ F : ℝ) * r ^ 4 * w627752 F ≤ M * w627752 F := mul_le_mul_of_nonneg_right w627551 (by linarith)
  have w956424 : 0 ≤ (w859182 (finrank ℚ F) : ℝ) * w627752 F := mul_nonneg hbc (by linarith)
  have w607361 : (finrank ℚ F + q + 1 : ℝ) ≤ (finrank ℚ F + q + 1) * w627752 F := le_mul_of_one_le_right hn.le hL
  have w055488 : (finrank ℚ F + q + 1 + 1 : ℝ) * w627752 F ≤ P * w627752 F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w800715 : (finrank ℚ F : ℝ) * w627752 F + Real.log (2 * (finrank ℚ F + q + 1)) <
      (w316249 (finrank ℚ F) q r : ℝ) * (w627752 F + B) := by
    linarith
  have hnum : R.num ≠ 0 := by
    intro h0
    have hw := hR.w390754 (Classical.arbitrary (InfinitePlace F))
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, hnum, mul_ne_zero hR.w037721 hR.w257744.2.2.2, ?_, ?_, ?_⟩
  ·
    have := hR.coeff i
    linarith
  ·
    rw [w269138 hR.w257744.1]
    have := mul_le_mul_of_nonneg_left hR.w812382 hr0
    linarith
  ·
    have := hR.w517859
    rw [w269138 hR.w257744.2.1]
    linarith
  ·
    have h1 := hR.w115058
    have h2 := hR.w720017
    rw [w269138 hR.w257744.2.2.1]
    linarith
  ·
    have h1 := (w220073 F (w009707 (R.v489398 G) 0 1) R.w139132).1
    have h2 : w168457 (w009707 (R.v489398 G) 0 1) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) := by
      rw [w730899 hR.w475112]
      exact hR.coeff _
    have h3 := hR.w224695
    have h4 : (8 * (q : ℝ) ^ 2 + 1) * (q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ≤
        (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q + 1) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    unfold w826054.v565426
    linarith
  ·
    have := hR.w391816
    linarith
  ·
    have := hR.w269857
    linarith
  ·
    have hsum := w961397 R.num hnum
    have w098827 := w889461 (F := F)
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (w351061.ht ((a : F) / b) - finrank ℚ F * w627752 F -
        Real.log (2 * (finrank ℚ F + q + 1))) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R.num : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hR.w390754 w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, w098827, hsum] at hle
    have h2 := w900382 (Algebra.norm ℤ R.num)
    have h3 : (finrank ℚ F : ℝ) * (w351061.ht ((a : F) / b) - w316249 (finrank ℚ F) q r * (w627752 F + B)) ≤
        (finrank ℚ F : ℝ) * (w351061.ht ((a : F) / b) - finrank ℚ F * w627752 F -
          Real.log (2 * (finrank ℚ F + q + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    unfold w370835 at hle
    linarith

end w439130.w000119
