import P.M27980

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466

variable {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k)

theorem w032453 (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

theorem w079592 (h₀ : E.w932892 (0, 1)) (s : Finset Nat.Primes) (e : ℕ) :
    ∑ ℓ ∈ s, A.w884184 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) * Real.log ℓ ≤
      d.deg (E.w915440 e) - d.deg (E.w915440 (e + 1)) + d.deg ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) +
        4 * w894435 (2 * e + 2) := by
  have word := w797744 E.tov999155 E.fin
  have part : ∑ ℓ ∈ s, Real.log ℓ * A.w884184 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) ≤
      A.v918804 (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) :=
    (w337974 (d.summable (w645948.ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : v385319 (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [v385319]
  have im : w373349 (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) = (E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e) := by
    have h := w668174.w806848 (p := (0, 1)) E (by rw [hq]; exact h₀) e
    rw [hq] at h
    exact h
  have h₁ := w645948.w174781 d (word (e + 1))
  have h₂ := w645948.w151285 d (word e)
  have h₄ : w894435 (e + 1 + 1) ≤ w894435 (2 * e + 2) := w818903 (by omega)
  have h₅ : w894435 (2 * e + 1) ≤ w894435 (2 * e + 2) := w818903 (by omega)
  rw [v622112.w907786, w645948.w938356 E h₀, im] at h₁
  simp only [mul_comm _ (Real.log _)]
  linarith

theorem w403697 : v739701 := by
  intro A d k E h₀ s
  have word := w797744 E.tov999155 E.fin
  have hq : v385319 (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [v385319]
  have w501155 : w904492.w327685 (E.v892529 (0, 1)) E.w492462 := by
    have h := w668174.w093978 (p := (0, 1)) E (by rw [hq]; exact h₀)
    rw [hq] at h
    exact h
  have hD := d.w431786 (v001272.triv A) (w893040 E.tov999155 E.fin (0, 1)) w501155
  simp only [d.w115126, d.w772610] at hD
  have lhs : ∑ ℓ ∈ s, w645948.w099884 E ℓ * Real.log ℓ =
      ∑ e ∈ Finset.range (2 * E.w492462), ∑ ℓ ∈ s,
          A.w884184 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) * Real.log ℓ := by
    simp only [w645948.w099884, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.w285291 (E.fin v)
  unfold w052118
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.w492462 with hR | hR
  · have w423081 : d.D (E.v892529 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [w423081, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.w492462),
        ∑ ℓ ∈ s, A.w884184 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) * Real.log ℓ ≤
          (d.deg (E.w915440 e) - d.deg (E.w915440 (e + 1))) + d.deg ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) +
            4 * w894435 (4 * E.w492462) := fun e he => by
      have step := w079592 d E h₀ s e
      have w194281 : w894435 (2 * e + 2) ≤ w894435 (4 * E.w492462) :=
          w818903 (by have := Finset.mem_range.1 he; omega)
      linarith
    have w033192 : ∑ e ∈ Finset.range (2 * E.w492462), (d.deg (E.w915440 e) - d.deg (E.w915440 (e + 1))) =
        d.deg (E.w915440 0) - d.deg (E.w915440 (2 * E.w492462)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.w492462), d.deg ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) =
        -d.D (E.v892529 (0, 1)) := by
      rw [w032453, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, w033192, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have w868153 := w982506.w375583 E d hR (e := 2 * E.w492462) (by omega) ∅
    simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at w868153
    have top := d.nonpos _ (word 0)
    have w194281 := w645948.w716618 hR (w645948.w587268 E hR)
    linarith

end w439130.E.v307400
