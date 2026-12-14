module
public import P.M41487

public section

noncomputable section

namespace w387988.w206840

open MvPolynomial w439130.V.w618655

private def w402795 (n : ℕ) (q : ℚ) : ℤ := q.num * (n / q.den : ℕ)

private theorem w586204 {n : ℕ} {q : ℚ} (h : q.den ∣ n) :
    (w402795 n q : ℚ) = q * n := by
  obtain ⟨k, rfl⟩ := h
  rw [w402795, Nat.mul_div_cancel_left _ q.den_pos]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

private def w380106 (n : ℕ) (Q : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ Q.support, monomial m (w402795 n (Q.coeff m))

private theorem w582008 (n : ℕ) (Q : MvPolynomial (Fin 2) ℚ) (m : Fin 2 →₀ ℕ) :
    (w380106 n Q).coeff m = w402795 n (Q.coeff m) := by
  rw [w380106, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.1 hm]
    simp [w402795]

private theorem w436396 {n : ℕ} {Q : MvPolynomial (Fin 2) ℚ}
    (h : ∀ m, (Q.coeff m).den ∣ n) :
    map (Int.castRingHom ℚ) (w380106 n Q) = C (n : ℚ) * Q := by
  ext m
  rw [coeff_map, coeff_C_mul, w582008, eq_intCast, w586204 (h m),
    mul_comm]

private theorem w797177 {g : ℕ} {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q.totalDegree ≤ g) :
    Q.support.card ≤ (g + 1) ^ 2 := by
  have hle {m : Fin 2 →₀ ℕ} (hm : m ∈ Q.support) (i : Fin 2) : m i ≤ g :=
    ((Finsupp.le_degree i m).trans (le_totalDegree hm)).trans hQ
  calc Q.support.card ≤ (Finset.range (g + 1) ×ˢ Finset.range (g + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) ?_
        · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.lt_succ_of_le (hle hm 0), Nat.lt_succ_of_le (hle hm 1)⟩
        · intro m _ m' _ hmm'
          simp only [Prod.mk.injEq] at hmm'
          ext i
          fin_cases i
          exacts [hmm'.1, hmm'.2]
    _ = (g + 1) ^ 2 := by simp [sq]

theorem w705882 : w984918 := by
  intro G G' hG g Q hQ w795580 hcoeff t ht
  have hden (m : Fin 2 →₀ ℕ) : (Q.coeff m).den ∣ g.factorial :=
    Nat.dvd_factorial (Q.coeff m).den_pos (hcoeff m).2
  have w428092 := w436396 hden
  set H := w380106 g.factorial Q
  have hsupp : H.support ⊆ Q.support := fun m hm ↦ by
    rw [mem_support_iff, w582008] at hm
    rw [mem_support_iff]
    rintro h0
    simp [h0, w402795] at hm
  have w736450 (m : Fin 2 →₀ ℕ) : (H.coeff m).natAbs ≤ g * g.factorial := by
    rw [w582008, w402795, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hcoeff m).1 (Nat.div_le_self _ _)
  have hsum : ∑ m ∈ H.support, (H.coeff m).natAbs ≤ (g + 1) ^ 2 * (g * g.factorial) :=
    calc ∑ m ∈ H.support, (H.coeff m).natAbs ≤ ∑ m ∈ Q.support, (H.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ ≤ Q.support.card * (g * g.factorial) := Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ w736450 m
      _ ≤ (g + 1) ^ 2 * (g * g.factorial) := Nat.mul_le_mul_right _ (w797177 w795580)
  have hg₀ : g ≤ G^[0] g := le_rfl
  have hg₁ : g + 1 ≤ G^[1] g := by simpa using hG.1.v269580 g
  have htwo : 2 ≤ G^[1] g := by
    have := hG.1.w188650 g
    rw [Function.iterate_one]
    omega
  have hsq : (g + 1) ^ 2 ≤ G^[2] g := hG.1.v049081 hg₁ htwo
  have w728137 : g * g.factorial ≤ G^[2] g :=
    hG.1.v904578 (hG.1.up hg₀ (by norm_num)) (hG.1.v435866 hg₀)
  have hN : (g + 1) ^ 2 * (g * g.factorial) ≤ G' g := hG.le (hG.1.v904578 hsq w728137) (by norm_num)
  refine ⟨H, fun h0 ↦ ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [h0, map_zero, eq_comm, mul_eq_zero, C_eq_zero, Nat.cast_eq_zero] at w428092
    exact w428092.elim g.factorial_ne_zero hQ
  · refine (mem_restrictTotalDegree (Fin 2) _ H).mp fun m hm ↦ ?_
    exact ((le_totalDegree (hsupp hm)).trans w795580).trans (hG.le hg₀ (by norm_num))
  · exact (hsum.trans hN).trans Nat.lt_two_pow_self.le
  · rw [aeval_def, algebraMap_int_eq, ← eval_map, w428092, eval_mul, ht, mul_zero]

end w387988.w206840
