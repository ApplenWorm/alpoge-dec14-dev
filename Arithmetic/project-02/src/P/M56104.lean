module
public import P.M84852
public import P.M40411

@[expose] public section

noncomputable section
namespace w387988.w607049.w726380
open MvPolynomial w439130.V.w618655

variable {ι T F : Type} [Fintype ι] [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {w601201 : T → ι → MvPolynomial ι ℤ}

omit [Fintype ι] in
theorem w810298 {w044916 : ℕ} (hD : ∀ t l, v992012 w044916 (w601201 t l))
    (w188873 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (w601201 t l)) (t : T) (l : ι) :
    v686540 w J 1 w044916 (MvPowerSeries.pderiv t (w l)) :=
  ⟨w601201 t l, hD t l, by rw [pow_one, mul_comm]; exact w188873 t l⟩

theorem v686540.v282541 {m N b w521249 w044916 : ℕ} (hcard : Fintype.card ι ≤ m) (w513829 : v992012 w521249 J)
    (hD : ∀ t l, v992012 w044916 (w601201 t l))
    (w188873 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (w601201 t l))
    {f : MvPowerSeries T F} (h : v686540 w J N b f) (t : T) :
    v686540 w J (N + 2) (N + 2 * b + 2 * w521249 + w044916 + m + 1) (MvPowerSeries.pderiv t f) := by
  obtain ⟨A, hA, hfA⟩ := h
  set D := MvPowerSeries.pderiv (R := F) t
  set j := aeval w J
  have hchain : ∀ P : MvPolynomial ι ℤ,
      j * D (aeval w P) = aeval w (∑ l, MvPolynomial.pderiv l P * w601201 t l) := by
    intro P
    rw [w782690.w266774, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ← w188873 t l]
    ring
  have w462571 : ((N : MvPowerSeries T F) * j ^ (N - 1)) * j = N * j ^ N := by
    rcases N with _ | N
    · simp
    · simp [pow_succ, mul_assoc]
  have hquot : D f * j ^ (N + 2) = j * (j * D (aeval w A)) - N * aeval w A * (j * D j) := by
    have hD := congrArg D hfA
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul] at hD
    rw [← hD, ← hfA]
    linear_combination (-(f * j * D j)) * w462571
  refine ⟨J * ∑ l, MvPolynomial.pderiv l A * w601201 t l -
    C (N : ℤ) * A * ∑ l, MvPolynomial.pderiv l J * w601201 t l, ?_, ?_⟩
  · have hsum : ∀ {g : ℕ} (P : MvPolynomial ι ℤ), v992012 g P →
        v992012 (2 * g + w044916 + m) (∑ l, MvPolynomial.pderiv l P * w601201 t l) := fun P hP =>
      v992012.mono (by rw [Finset.card_univ]; omega)
        (v992012.v078602 Finset.univ _ fun l _ =>
          v992012.mul (v992012.v282541 l hP) (hD t l))
    have hN : v992012 N (C (N : ℤ) : MvPolynomial ι ℤ) :=
      w191211 _ (by simpa using Nat.lt_two_pow_self.le)
    exact v992012.v121055
      (v992012.mono (by omega) (v992012.mul w513829 (hsum A hA)))
      (v992012.mono (by omega)
        (v992012.mul (v992012.mul hN hA) (hsum J w513829)))
  · rw [hquot, map_sub, map_mul, map_mul, map_mul, ← hchain, ← hchain, aeval_C]
    simp [j]

end w387988.w607049.w726380
