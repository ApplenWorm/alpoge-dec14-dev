module

public import P.M49231

@[expose] public section

namespace w387988.w007212

open Real

private theorem w597645 {m n : ℕ} (h : m.Coprime n) :
    Disjoint m.factorization.support n.factorization.support := by
  simpa [Nat.support_factorization] using h.disjoint_primeFactors

private theorem w940817 {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    w824164 (m * n) A B = w824164 m A B * w824164 n A B := by
  rw [w824164, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (w597645 h)]
  rfl

private theorem w699003 (f : ℕ → ℤ → ℤ → ℕ) {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    w828620 f (m * n) A B = w828620 f m A B * w828620 f n A B := by
  rw [w828620, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (w597645 h)]
  rfl

private theorem w837342 (hper : w102463) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : w551861 f) (n : ℕ) :
    w184382 (n ^ 6) fun A B =>
      (w824164 n A B : ℝ) * w828620 f n A B ^ ((5 : ℝ) / 6) := by
  intro A B A' B' hA hB
  dsimp only
  push_cast at hA hB
  obtain ⟨hs, w890153⟩ := hper f hf n A B A' B' hA hB
  by_cases h0 : w824164 n A B = 0
  · simp [h0, ← hs]
  · rw [hs, w890153 h0]

theorem w599083 : w200200 := by
  intro w130404 hper w700477 f hf
  refine ⟨by simp [w571709, w483467], by simp [w571709, w483467, w824164,
    w828620], fun m n hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [(Nat.coprime_zero_left _).mp hmn, w571709, w483467]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(Nat.coprime_zero_right _).mp hmn, w571709, w483467]
  calc w571709 f (m * n)
      = w483467 (m ^ 6 * n ^ 6) fun A B =>
          ((w824164 m A B : ℝ) * w828620 f m A B ^ ((5 : ℝ) / 6)) *
            ((w824164 n A B : ℝ) * w828620 f n A B ^ ((5 : ℝ) / 6)) := by
        rw [w571709, mul_pow]
        congr 1
        funext A B
        rw [w940817 hmn, w699003 f hmn, Int.cast_mul,
          mul_rpow ((w700477 f m A B).2 hm).1.le ((w700477 f n A B).2 hn).1.le]
        ring
    _ = w571709 f m * w571709 f n :=
        w130404 _ _ _ _ (pow_pos hm 6) (pow_pos hn 6) (hmn.pow 6 6)
          (w837342 hper hf m) (w837342 hper hf n)

end w387988.w007212
