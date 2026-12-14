module
public import P.M77217
public import P.M35341

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

theorem w443295 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : w000119 d F) : 1 ≤ w859874 F := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    have h := hF.2
    rw [map_zero] at h
    exact not_squarefree_zero h
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have h0 : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem w288308 : w584951 := by
  intro n d C κ β _ hPos F hF x y hxy w713276 w285666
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
  have w908336 : 1 ≤ w859874 F := w443295 hF
  have w335092 : 0 < w859874 (w505077 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (w443295 hF')
  have w538143 : 0 ≤ w859874 G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have w642148 : w859874 (w505077 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * w859874 F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have w731517 : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast w731517
    calc w859874 (w505077 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * w859874 G := w292945 _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * w859874 F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) w406982 w538143 (by positivity)
  have w170649 : w696871 x y = (v : ℝ) := by
    simp only [w696871, w573381, Int.cast_max, Int.cast_abs]
  have w800729 : ((w836684 C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold w836684
    push_cast
    ring
  rw [w800729, w170649] at w285666
  rw [w170649]
  have w447218 : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have w159613 : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left w447218
  have hC : (C : ℝ) * (1 + Real.log (w859874 (w505077 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [w159613]
    exact w278640 w908336 w335092 w642148 w285666
  have key := hPos (w505077 (-(j : ℤ)) 1 1 0 G) hF' w754179 v (u + j * v) w961853 (by linarith) w627120
    (by nlinarith) hw' (by rw [w107972]; exact w713276) hC
  rw [w159613, w107972] at key
  exact key

end w439130.v447140
