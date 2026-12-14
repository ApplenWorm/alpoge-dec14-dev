import P.M83199

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.v100749.w171993

open w439130.w705092.w151119

variable {R : Type} [CommRing R]

private lemma w646326 {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} {n₁ n₂ : ℕ}
    {H₁ H₂ : w042895 R} (h₁ : H₁.IsHomogeneous n₁) (e₁ : y * X 0 ^ n₁ = aeval X H₁)
    (h₂ : H₂.IsHomogeneous n₂) (e₂ : y * X 2 ^ n₂ = aeval X H₂) (i j : ℕ) (hij : i + j = n₁ + n₂) :
    ∃ H : w042895 R, H.IsHomogeneous (n₁ + n₂) ∧ y * (X 0 ^ i * X 2 ^ j) = aeval X H := by
  rcases le_or_gt n₁ i with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨H₁ * (MvPolynomial.X 0 ^ k * MvPolynomial.X 2 ^ j), ?_, ?_⟩
    · have := h₁.mul ((isHomogeneous_X_pow (0 : Fin 3) k).mul (isHomogeneous_X_pow (2 : Fin 3) j))
      convert this using 1
      omega
    · rw [map_mul, ← e₁]
      simp only [map_mul, map_pow, aeval_X]
      ring
  · have hj : n₂ ≤ j := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    refine ⟨H₂ * (MvPolynomial.X 0 ^ i * MvPolynomial.X 2 ^ k), ?_, ?_⟩
    · have := h₂.mul ((isHomogeneous_X_pow (0 : Fin 3) i).mul (isHomogeneous_X_pow (2 : Fin 3) k))
      convert this using 1
      omega
    · rw [map_mul, ← e₂]
      simp only [map_mul, map_pow, aeval_X]
      ring

theorem v063466 {X : Fin 3 → R⸨X⸩} (h₀ : (X 0).coeff 0 = 0) (h₁ : (X 1).coeff 0 = 1)
    (h₂ : (X 2).coeff 0 = 0) (y : R⸨X⸩) :
    v024771 X y ↔ (∃ (n : ℕ) (H : w042895 R), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : w042895 R), H.IsHomogeneous n ∧ y * X 2 ^ n = aeval X H := by
  constructor
  · intro hy
    constructor
    · obtain ⟨n, H, hH, e⟩ := hy ![1, 0, 0] (by simp [Fin.sum_univ_three, h₀])
      exact ⟨n, H, hH, by simpa [Fin.sum_univ_three] using e⟩
    · obtain ⟨n, H, hH, e⟩ := hy ![0, 0, 1] (by simp [Fin.sum_univ_three, h₂])
      exact ⟨n, H, hH, by simpa [Fin.sum_univ_three] using e⟩
  · rintro ⟨⟨n₁, H₁, hH₁, e₁⟩, ⟨n₂, H₂, hH₂, e₂⟩⟩ l hl
    have hl₁ : l 1 = 0 := by simpa [Fin.sum_univ_three, h₀, h₁, h₂] using hl
    set N := n₁ + n₂
    have key : ∀ m : ℕ, m ≤ N → ∃ H : w042895 R, H.IsHomogeneous N ∧
        y * (X 0 ^ m * X 2 ^ (N - m)) = aeval X H := fun m hm =>
      w646326 hH₁ e₁ hH₂ e₂ m (N - m) (by omega)
    choose! K hK using key
    refine ⟨N, ∑ m ∈ Finset.range (N + 1),
      C (l 0 ^ m * l 2 ^ (N - m) * (N.choose m : R)) * K m, ?_, ?_⟩
    · refine IsHomogeneous.sum _ _ _ fun m hm => (hK m ?_).1.C_mul _
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    · have hsum : ∑ i, l i • X i = l 0 • X 0 + l 2 • X 2 := by
        simp [Fin.sum_univ_three, hl₁]
      rw [hsum, add_pow, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [map_mul, ← (hK m hmN).2, aeval_C]
      have hC (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
        rw [HahnSeries.algebraMap_apply' ℤ, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, HahnSeries.ofPowerSeries_C]
      simp only [← HahnSeries.C_mul_eq_smul, hC, mul_pow, map_mul, map_pow, map_natCast]
      ring

end w439130.w705092.w151119.w438592.v100749.w171993
