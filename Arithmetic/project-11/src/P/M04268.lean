import P.M12104
import P.M88585
import P.M07785
import P.M40518

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w403962.w620020
open w357961 w357961.v746865 w903466

variable {A : v746865} (d : v622112 A) {k : ℕ}

private theorem w032453 (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range, Finset.mem_Ioc] at he ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro e _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro e _
    push_cast
    rfl

private theorem w079592 (E : w494126 A k) (h₀ : E.w932892 (0, 1)) (s : Finset Nat.Primes)
    (e : ℕ) :
    ∑ ℓ ∈ s, A.w884184 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) * Real.log ℓ ≤
      d.deg (E.w915440 e) - d.deg (E.w915440 (e + 1)) + d.deg ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) +
        4 * w894435 (2 * e + 2) := by
  have word := w797744 E.tov999155 E.fin
  have part : ∑ ℓ ∈ s, A.w884184 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) * Real.log ℓ ≤
      A.v918804 (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) := by
    simp only [mul_comm _ (Real.log _)]
    exact (w337974 (d.summable _ _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : v385319 (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [v385319]
  have im : w373349 (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) =
      (E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e) := by
    simpa [hq] using w668174.w806848 (p := (0, 1)) E (by rw [hq]; exact h₀) e
  have ev := w645948.w174781 d (word (e + 1))
  have mul := w645948.w151285 d (word e)
  have h₁ : w894435 (e + 1 + 1) ≤ w894435 (2 * e + 2) := w818903 (by omega)
  have h₂ : w894435 (2 * e + 1) ≤ w894435 (2 * e + 2) := w818903 (by omega)
  rw [v622112.w907786, w645948.w938356 E h₀, im] at ev
  linarith

theorem w262144 (E : w494126 A k) (h₀ : E.w932892 (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, w645948.w099884 E ℓ * Real.log ℓ ≤ w453009 d E := by
  have word := w797744 E.tov999155 E.fin
  have hq : v385319 (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [v385319]
  have w501155 : w904492.w327685 (E.v892529 (0, 1)) E.w492462 := by
    simpa [hq] using w668174.w093978 (p := (0, 1)) E (by rw [hq]; exact h₀)
  have hD := d.w431786 (v001272.triv A) (w893040 E.tov999155 E.fin (0, 1)) w501155
  simp only [d.w115126, d.w772610] at hD
  have lhs : ∑ ℓ ∈ s, w645948.w099884 E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.w492462),
      ∑ ℓ ∈ s, A.w884184 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) * Real.log ℓ := by
    simp only [w645948.w099884, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.w285291 (E.fin v)
  rw [w453009, lhs]
  rcases Nat.eq_zero_or_pos E.w492462 with hR | hR
  · have w423081 : d.D (E.v892529 (0, 1)) = 0 := by simp [hD, hR]
    simp only [w423081, hR, mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  have one : ∀ e ∈ Finset.range (2 * E.w492462),
      ∑ ℓ ∈ s, A.w884184 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) * Real.log ℓ ≤
        (d.deg (E.w915440 e) - d.deg (E.w915440 (e + 1))) +
          d.deg ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) + 4 * w894435 (4 * E.w492462) := fun e he => by
    have step := w079592 d E h₀ s e
    have w609506 : w894435 (2 * e + 2) ≤ w894435 (4 * E.w492462) := w818903 (by have := Finset.mem_range.1 he; omega)
    linarith
  have steps : ∑ e ∈ Finset.range (2 * E.w492462), d.deg ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) =
      -d.D (E.v892529 (0, 1)) := by
    rw [w032453, hD, neg_neg]
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub', steps,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  push_cast at sum
  have w868153 := w982506.w375583 E d hR (e := 2 * E.w492462) (by omega) ∅
  simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at w868153
  have top := d.nonpos _ (word 0)
  have w194281 := w645948.w716618 hR (w645948.w587268 E hR)
  linarith

end w403962.w620020
