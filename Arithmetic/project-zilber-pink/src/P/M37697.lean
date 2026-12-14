import P.M06702

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w720238
variable {A : v166225} {k : ℕ} (E : A.B.w494126 k)

theorem w346928 (e : ℕ) : A.B.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (E.fin v).2) e e).2

theorem w893040 (h₀ : E.w932892 (0, 1)) : A.w152852 (E.v892529 (0, 1)) := by
  rw [← E.w775319 h₀]
  refine ⟨(E.w677824.image (·.v892529 (0, 1))).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [w904492.v999155.w567093, E.w515711 _ h₀.1]
  exact v747052.v968609.map _ (E.w686196 (fun v => (E.fin v).2) _ _).1

theorem w093978 (h₀ : E.w932892 (0, 1)) : w904492.w327685 (E.v892529 (0, 1)) E.w492462 :=
  E.w775319 h₀ ▸ E.w093978 h₀.1

theorem w587268 (hR : 1 ≤ E.w492462) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.w858857 v = 0 := by
    ext i j
    have : (E.w858857 v i j).natAbs ≤ v232916 (E.w858857 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.w858857 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem w716618 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * w894435 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have w837062 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) w837062
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [w894435]
  push_cast at this ⊢
  linarith

theorem w032453 (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.v957260 (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.v957260 (y.step i) := by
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

end w720238

open w720238 in
theorem w369712 (w878374 : w435915) (w123472 : w897541) (w105017 : w809431) : w720238 := by
  intro A k E h₀ s
  have hD := w105017 A _ E.w492462 (w893040 E h₀) (w093978 E h₀)
  have lhs : ∑ ℓ ∈ s, w574944 A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.w492462),
      ∑ ℓ ∈ s, (A.B.w546686 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1))).toReal * Real.log ℓ := by
    simp only [w574944, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.w285291 (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.w492462 with hR | hR
  · have w423081 : A.D (E.v892529 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [w423081, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.w492462),
        ∑ ℓ ∈ s, (A.B.w546686 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.w915440 e) - A.dg.deg (E.w915440 (e + 1))) + A.v957260 ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) +
            4 * w894435 (4 * E.w492462) := fun e he => by
      have step := w878374 A E h₀ s e
      have w194281 : w894435 (2 * e + 2) ≤ w894435 (4 * E.w492462) := w818903 (by have := Finset.mem_range.1 he; omega)
      linarith
    have w033192 : ∑ e ∈ Finset.range (2 * E.w492462), (A.dg.deg (E.w915440 e) - A.dg.deg (E.w915440 (e + 1))) =
        A.dg.deg (E.w915440 0) - A.dg.deg (E.w915440 (2 * E.w492462)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.w492462), A.v957260 ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) =
        -A.D (E.v892529 (0, 1)) := by
      rw [w032453, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, w033192, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have w868153 := w123472 A E (2 * E.w492462) (by omega) hR
    rw [Finset.sum_neg_distrib] at w868153
    have top := A.dg.nonpos _ (w346928 E 0)
    have hH := w587268 E hR
    have w194281 := w716618 hR hH
    have w463900 : 0 ≤ Real.log (2 * E.H * E.w492462) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.w492462 := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) := mul_nonneg (by positivity) w463900
    nlinarith

end w439130.w906888.v602443.w237942
