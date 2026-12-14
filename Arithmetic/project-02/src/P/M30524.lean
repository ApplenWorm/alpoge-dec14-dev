import P.M58238

noncomputable section

namespace w439130.w285463.v861911



section w819999
open Module NumberField MvPolynomial Height

theorem w674086 {E : Type} [Field E] [NumberField E] (n : ℕ) :
    logHeight₁ (n : E) ≤ n * Real.log 2 * finrank ℚ E := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := logHeight₁_add_le (n : E) 1
    have hw : (totalWeight E : ℝ) = finrank ℚ E := by exact_mod_cast totalWeight_eq_finrank E
    rw [hw, logHeight₁_one] at h
    push_cast
    linarith

theorem w983225 {E : Type} [Field E] [NumberField E] (a : ℤ) :
    logHeight₁ (a : E) ≤ a.natAbs * Real.log 2 * finrank ℚ E := by
  have h : logHeight₁ (a : E) = logHeight₁ (a.natAbs : E) := by
    rcases Int.natAbs_eq a with ha | ha
    · conv_lhs => rw [ha]
      simp
    · conv_lhs => rw [ha]
      simp [logHeight₁_neg]
  rw [h]
  exact w674086 a.natAbs

theorem w197737 {ι : Type} [Fintype ι] (Q : MvPolynomial ι ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E] (w : ι → E),
      logHeight₁ (eval₂Hom (Int.castRingHom E) w Q) ≤
        C * (∑ i, logHeight₁ (w i) + finrank ℚ E) := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs * Real.log 2, by positivity, fun E _ _ w => ?_⟩
    have h1 := w983225 (E := E) a
    have h2 : 0 ≤ ∑ i, logHeight₁ (w i) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
    have h3 : 0 ≤ (a.natAbs : ℝ) * Real.log 2 := by positivity
    have he : eval₂Hom (Int.castRingHom E) w (C a) = (a : E) := by simp
    rw [he]
    nlinarith [mul_nonneg h3 h2]
  | add p q hp hq =>
    obtain ⟨C₁, hC₁, h₁⟩ := hp
    obtain ⟨C₂, hC₂, h₂⟩ := hq
    refine ⟨C₁ + C₂ + Real.log 2, by positivity, fun E _ _ w => ?_⟩
    have h2 : 0 ≤ ∑ i, logHeight₁ (w i) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
    have ha := logHeight₁_add_le (eval₂Hom (Int.castRingHom E) w p)
      (eval₂Hom (Int.castRingHom E) w q)
    have hw : (totalWeight E : ℝ) = finrank ℚ E := by exact_mod_cast totalWeight_eq_finrank E
    rw [hw] at ha
    rw [map_add]
    nlinarith [h₁ E w, h₂ E w, mul_nonneg hl h2]
  | mul_X p n hp =>
    obtain ⟨C₁, hC₁, h₁⟩ := hp
    refine ⟨C₁ + 1, by positivity, fun E _ _ w => ?_⟩
    have h2 : 0 ≤ ∑ i, logHeight₁ (w i) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
    have hn : logHeight₁ (w n) ≤ ∑ i, logHeight₁ (w i) :=
      Finset.single_le_sum (fun i _ => zero_le_logHeight₁ (w i)) (Finset.mem_univ n)
    have hm := logHeight₁_mul_le (eval₂Hom (Int.castRingHom E) w p) (w n)
    have hd : (0 : ℝ) ≤ finrank ℚ E := by positivity
    rw [map_mul, eval₂Hom_X']
    nlinarith [h₁ E w]

end w819999

open Module NumberField MvPolynomial Height in
theorem w628744 : w229476 := by
  intro _ w744003 ι _ P
  choose C w819175 hC using fun Q : MvPolynomial ι ℤ => w197737 Q
  refine ⟨2 * ∑ i ∈ P.support, C (P.coeff i) + P.natDegree,
    fun E _ _ w α w713276 w432456 => ?_⟩
  have hb := w744003 E _ α w713276 w432456
  have h2 : 0 ≤ ∑ i, logHeight₁ (w i) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hsum : ∑ i ∈ (P.map (eval₂Hom (Int.castRingHom E) w)).support,
      logHeight₁ ((P.map (eval₂Hom (Int.castRingHom E) w)).coeff i) ≤
        (∑ i ∈ P.support, C (P.coeff i)) * (∑ i, logHeight₁ (w i) + finrank ℚ E) := by
    calc _ ≤ ∑ i ∈ P.support, logHeight₁ ((P.map (eval₂Hom (Int.castRingHom E) w)).coeff i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Polynomial.support_map_subset _ P)
            (fun _ _ _ => zero_le_logHeight₁ _)
      _ ≤ ∑ i ∈ P.support, C (P.coeff i) * (∑ i, logHeight₁ (w i) + finrank ℚ E) :=
          Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_map]; exact hC _ E w
      _ = _ := by rw [Finset.sum_mul]
  have w795580 : ((P.map (eval₂Hom (Int.castRingHom E) w)).natDegree : ℝ) ≤ P.natDegree := by
    exact_mod_cast Polynomial.natDegree_map_le
  have hd : (0 : ℝ) ≤ finrank ℚ E := by positivity
  have hP : (0 : ℝ) ≤ P.natDegree := by positivity
  nlinarith [mul_le_mul_of_nonneg_left w795580 hd, mul_nonneg hP h2]

end w439130.w285463.v861911
