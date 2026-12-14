module
public import P.M76318

@[expose] public section

noncomputable section

namespace w387988.w703637

open Finset

private theorem w991866 {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : w456105 G) : ∃ i, G i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact not_isUnit_zero (hG 0 fun i => by simp [h i])

private theorem w407352 (P : MvPolynomial (Fin 0) ℤ) (x : Fin 0 → ℤ) :
    MvPolynomial.eval x P = P.coeff 0 := by
  conv_lhs => rw [P.as_sum]
  rw [MvPolynomial.eval_sum]
  have hsub : P.support ⊆ {0} := fun m _ => by
    simp [Subsingleton.elim m 0]
  rw [Finset.sum_subset hsub (fun m _ hm => by simp_all)]
  simp

private theorem w870997 (P : MvPolynomial (Fin 0) ℤ)
    (h : P.coeff 0 = 0) : P = 0 := by
  ext m
  simp [Subsingleton.elim m 0, h]

private theorem w026649 (lo hi : Fin 0 → ℤ) : #(Icc lo hi) = 1 := by
  simp [Pi.card_Icc]

private theorem w917465 {s : ℕ}
    {G : Fin s → MvPolynomial (Fin 0) ℤ} {e H : ℕ} (hG : w456105 G)
    (hsize : ∀ i, w841495 e H (G i)) {z : ℕ} {lo hi : Fin 0 → ℤ}
    (hc : w505408 G z lo hi ≠ 0) : z < H := by
  classical
  obtain ⟨i, w802658⟩ := w991866 hG
  unfold w505408 at hc
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hc
  obtain ⟨-, p, hp, w042980, hdvd⟩ := Finset.mem_filter.mp hx
  have hc0 : (G i).coeff 0 ≠ 0 := fun h => w802658 (w870997 _ h)
  have hpc : (p : ℤ) ∣ (G i).coeff 0 := by simpa [w407352] using hdvd i
  have hle : p ≤ ((G i).coeff 0).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natCast_dvd.mp hpc)
  have hH : ((G i).coeff 0).natAbs ≤ H := by
    have := (hsize i).2 0
    rw [Int.abs_eq_natAbs] at this
    omega
  omega

theorem w033304 : w312240 := by
  intro s G e H hG hsize a z hz X _ lo hi _
  have hB : #(Icc lo hi) = 1 := w026649 lo hi
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz
  have hconst : w707188 0 s e H a = H := rfl
  rw [hB, hconst]
  have hle : w505408 G z lo hi ≤ 1 := by
    classical
    calc w505408 G z lo hi ≤ #(Icc lo hi) := by
          unfold w505408
          convert Finset.card_filter_le _ _
      _ = 1 := hB
  rcases Nat.eq_zero_or_pos (w505408 G z lo hi) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, Nat.cast_one, mul_one]
    positivity
  · have w787437 : z < H := w917465 hG hsize hpos.ne'
    have h1 : (w505408 G z lo hi : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : (1 : ℝ) ≤ (H : ℝ) / z := by
      rw [le_div_iff₀ hzpos, one_mul]
      exact_mod_cast w787437.le
    simpa using h1.trans h2

end w387988.w703637
