import P.M69746
import P.M38082

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140 MvPolynomial

private theorem w737927 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : w000119 d F) : F
    ≠ 0 := by
  rintro rfl
  have h := hF.2
  rw [map_zero] at h
  exact not_squarefree_zero h

private theorem w199718 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ w859874 Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem w503708 {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Φ ≠ 0) : 1 ≤ w859874 Φ := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hΦ)
  have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
      hm)

private theorem w929465 (x : ℤ) : ∃ s : ℤ, |s| = 1 ∧ s * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩

theorem w819138 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : w000119 d F) {x y : ℤ}
    (hxy : IsCoprime x y) :
    ∃ (G : MvPolynomial (Fin 2) ℤ) (u v : ℤ), w000119 d G ∧ w859874 G ≤ w859874 F ∧ 0 ≤ u ∧ u ≤ v ∧
      v = max |x| |y| ∧ IsCoprime u v ∧ w206100 G u v = w206100 F x y := by
  obtain ⟨s, hs, hsx⟩ := w929465 x
  obtain ⟨r, hr, w932241⟩ := w929465 y
  have w557112 : s * r = 1 ∨ s * r = -1 := by
    have h : |s * r| = 1 := by rw [abs_mul, hs, hr, one_mul]
    exact (abs_eq zero_le_one).mp h
  obtain ⟨a, b, hab⟩ := hxy
  rcases le_total |x| |y| with h | h
  · refine ⟨w505077 s 0 0 r F, |x|, |y|, w419824 ?_ hF, ?_, abs_nonneg x, h,
      (max_eq_right h).symm, ⟨a * s, b * r, by linear_combination hab + a * hsx + b * w932241⟩, ?_⟩
    · rcases w557112 with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · simpa [hs, hr] using w292945 s 0 0 r hF.1
    · rw [w316350]
      simp only [zero_mul, add_zero, zero_add, hsx, w932241]
  · refine ⟨w505077 0 s r 0 F, |y|, |x|, w419824 ?_ hF, ?_, abs_nonneg y, h,
      (max_eq_left h).symm, ⟨b * r, a * s, by linear_combination hab + a * hsx + b * w932241⟩, ?_⟩
    · rcases w557112 with h1 | h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    · simpa [hs, hr] using w292945 0 s r 0 hF.1
    · rw [w316350]
      simp only [zero_mul, add_zero, zero_add, hsx, w932241]

theorem w278640 {d C : ℕ} {L L' H : ℝ} (hL : 1 ≤ L) (hL' : 0 < L') (hle : L' ≤ ((d : ℝ) +
    2) ^ d * L)
    (hH : ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) ≤ H) : (C : ℝ) * (1 + Real.log L') ≤
        H := by
  have w463900 : Real.log L' ≤ d * Real.log ((d : ℝ) + 2) + Real.log L := by
    have h := Real.log_le_log hL' hle
    rwa [Real.log_mul (by positivity) (by linarith : (0 : ℝ) < L).ne', Real.log_pow] at h
  have hlg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg hL
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdl : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hlg
      w579870
  have hq : 0 ≤ (((d : ℝ) + 2) ^ 2 - 1) * Real.log L := mul_nonneg (by nlinarith) hℓ
  have hX : 1 + Real.log L' ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
  have w966046 : 0 ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by positivity
  have w819175 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  calc (C : ℝ) * (1 + Real.log L') ≤ (C : ℝ) * (((d : ℝ) + 2) ^ 2 * (1 + Real.log L)) :=
        mul_le_mul_of_nonneg_left hX w819175
    _ ≤ ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
    _ ≤ H := hH

theorem w952621 : w231272 := by
  intro d C κ _ hPos F hF
  unfold w123670
  intro x y hxy w713276 w285666
  obtain ⟨G, u, v, hG, w406982, hu, huv, w573381, hcop, w000881⟩ := w819138 hF hxy
  obtain ⟨j, hj1, w080892, hj⟩ := w043097 hG
  have hF' : w000119 d (w505077 (-(j : ℤ)) 1 1 0 G) := w419824 (Or.inr (by ring)) hG
  have w754179 : w206100 (w505077 (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [w316350]
    simpa using hj
  have hxv : |x| ≤ v := w573381 ▸ le_max_left _ _
  have hyv : |y| ≤ v := w573381 ▸ le_max_right _ _
  have w961853 : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have w574162 : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have w959299 : (j : ℤ) ≤ d + 1 := by exact_mod_cast w080892
  have w579870 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have w627120 : IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have w107972 : w206100 (w505077 (-(j : ℤ)) 1 1 0 G) v (u + j * v) = w206100 F x y := by
    rw [w316350, ← w000881]
    congr 1 <;> ring
  have w908336 : 1 ≤ w859874 F := w503708 (w737927 hF)
  have w335092 : 0 < w859874 (w505077 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (w503708 (w737927 hF'))
  have w642148 : w859874 (w505077 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * w859874 F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have w731517 : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast w731517
    calc w859874 (w505077 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * w859874 G := w292945 _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * w859874 F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) w406982 (w199718 G) (by positivity)
  have w170649 : w696871 x y = (v : ℝ) := by
    simp only [w696871, w573381, Int.cast_max, Int.cast_abs]
  have w800729 : ((w836684 C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold w836684
    push_cast
    ring
  rw [w800729, w170649] at w285666
  have w447218 : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have w159613 : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left w447218
  have hC : (C : ℝ) * (1 + Real.log (w859874 (w505077 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [w159613]
    exact w278640 w908336 w335092 w642148 w285666
  have hpos := hPos (w505077 (-(j : ℤ)) 1 1 0 G) hF' w754179
  unfold w459539 at hpos
  have key := hpos v (u + j * v) w961853 (by linarith) w627120 (by nlinarith) hw' (by rw [w107972]; exact
      w713276)
    hC
  simp only [w159613, w107972] at key
  rw [sub_zero, w170649]
  exact key

end w403962.w926509
