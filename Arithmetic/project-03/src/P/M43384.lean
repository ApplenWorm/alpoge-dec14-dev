import P.M42016
import P.M07896
import P.M12819
import P.M52950

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

private theorem w514959 {K : Type} [Field K] [NumberField K] : w321066 (0 : K) ≤ 0 := by
  have := (w317386 K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem w378951 {K : Type} [Field K] [NumberField K] : w321066 (1 : K) ≤ 0 := by
  have := (w317386 K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem w331414 {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : w321066 ((z : K) * y) ≤ D₀ + w321066 y := by
  have h0 := ((w930033 w070094) K (z : K) y).1
  have h1 := (w317386 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem w677842 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem w245283 {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, w321066 (P.coeff l) ≤ F) (hQ : ∀ i l, w321066 ((Q i).coeff l) ≤ F)
    (ha : ∀ i, w321066 (a i) ≤ A) (l : ℕ) :
    w321066 ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (w930033 w070094) K y z
  have w056727 : ∀ i, w321066 ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact w514959.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have w220495 : ∀ i, w321066 (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (w056727 i))
  have hsum := (w317386 K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, w321066 (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w220495 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have w463900 := w677842
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) w677842
  have h4 := hP l
  nlinarith

private theorem w583360 {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, w321066 (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      w321066 ((w878257 D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [w878257] using w514959
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have w424931 : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [w878257]
    split_ifs with w660186 hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact w378951.trans hB
        · exact w514959.trans hB
      · rw [coeff_zero]
        exact w514959.trans hB
    · refine (w245283 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans w424931
      have := w331414 (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (w245283 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans w424931
      have := w331414 (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact w514959.trans hB

theorem w166809 {K : Type} [Field K] [NumberField K] {s m : ℕ} (D₀ h : ℕ)
    (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, w321066 (c i) ≤ h) (a b : Fin s → Fin (2 * w518697 s D₀)) (l : ℕ) :
    w321066 ((w906295 D₀ c e a b).coeff l) ≤ w084524 s m D₀ h := by
  have hR := w583360 (w518697 s D₀) D₀ h c e he hc (w958964 s D₀)
  simp only [w906295, finsetSum_coeff, coeff_C_mul]
  have w220495 : ∀ i, w321066 (c i * (w878257 (w518697 s D₀) c e (w958964 s D₀)
      (w484003 (w518697 s D₀) a + e i) b).coeff l) ≤
      h + w958964 s D₀ * ((m : ℝ) + 1) ^ w958964 s D₀ * (h + D₀ + 1) :=
    fun i => ((w930033 w070094) K _ _).1.trans
      (add_le_add (hc i) (hR _ _ _))
  have hsum := (w317386 K).1 (Fin m) Finset.univ (fun i => c i *
    (w878257 (w518697 s D₀) c e (w958964 s D₀)
      (w484003 (w518697 s D₀) a + e i) b).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w220495 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (m : ℝ) * Real.log 2 ≤ m :=
    mul_le_of_le_one_right (Nat.cast_nonneg m) w677842
  have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ w958964 s D₀ := by positivity
  have w660186 : (h : ℝ) + w958964 s D₀ * ((m : ℝ) + 1) ^ w958964 s D₀ * (h + D₀ + 1)
      + 1 ≤ ((m : ℝ) + 1) ^ w958964 s D₀ * (w958964 s D₀ * (h + D₀ + 1) + 1)
        + h + 1 := by nlinarith
  have hout := mul_le_mul_of_nonneg_left w660186 (Nat.cast_nonneg (α := ℝ) m)
  unfold w084524
  push_cast
  nlinarith

end w439130.v447140.v204334
