import P.M89961
import P.M60646
import P.M62534

noncomputable section
namespace w439130.w660845
open MvPolynomial w357961.w560388.w846893
open D

theorem w480909 : v176865 := by
  intro p hp K hK w344882 r m P A w465394 w926895 e n c k hm hr1 hP hA w076856 w400209 hrel w578897 hk
  have hL := w814579 (p := p) (K := K) w197213 (isHomogeneous_X K (1 : Fin 2))
    (by simp) (T := e) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hη
  have hg := w815844 (p := p) m (e * 1 + n + 1)
  have h1 : (C m : v129527 K w184290) ^ p - (X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : v129527 K w184290) ^ p)
    ((X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ p) (e * 1 + n + 1)
  have w354342 : (C m : v129527 K w184290) ^ (p * (e * 1 + n + 1)) =
      (X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ (p * (e * 1 + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : v129527 K w184290) ^ p) ^ i *
        ((X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : v129527 K w184290) * h2 + (∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : v129527 K w184290) ^ p) ^ i *
      ((X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i)) * h1
  have w759487 := w087964 w354342 hη hrel
  have hk' : 2 * ((n : ℝ) + 1 + ((e * 1 : ℕ) : ℝ)) + c ≤ k := by
    rw [mul_one]
    exact_mod_cast hk
  have hLr : ((e * 1 + n + 1 : ℕ) : ℝ) = ((e * 1 : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have w271105 : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((e * 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := w743988 r w578897 0
  have he := (w743988 r w578897 1).1
  have hmem : (C m : v129527 K w184290) ^ (p * (e * 1 + n + 1)) * P ∈
      (Submodule.span K {w199037 p w184290 K (X 0) ^ (n + 1)} ⊔ w783971 p K 2 k r) * w271546 p w184290 K 1 k := by
    rw [w759487]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (w282860 (w294710 ha hA) ?_) (w282860 (w294710 hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (w282860 (w294710 ha w076856) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (w282860 (w294710 ha w400209) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (w282860 (w294710 hg hP) (by linarith))
  have hu : (m ^ (p * (e * 1 + n + 1)))⁻¹ • ((C m : v129527 K w184290) ^ (p * (e * 1 + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end w439130.w660845
