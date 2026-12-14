import P.M12723

noncomputable section

namespace w439130.v861911.v084879

open NumberField Height MvPolynomial Module

namespace w248077

theorem w965119 {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous 0) (hz : eval z G = 0) : G = 0 := by
  by_contra h
  have h0 : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hG.totalDegree h)
  rw [h0, eval_C] at hz
  exact h (h0.trans (by rw [hz, map_zero]))

theorem v065462 {F : Type} [Field F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    {z : Fin 3 → F} (hG : G.IsHomogeneous N) (w387345 : w778724 Λ G) (hz : eval z G = 0) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · have h0 := w965119 hG hz
    obtain ⟨c, hc, -⟩ := w387345 (fun _ => 1) (by intro h; simpa using congrFun h 0) (by simp [h0])
    simp [h0] at hc
  · exact h

theorem w239814 {F : Type} (z : Fin 3 → F) (y : Fin 1 → Fin 3 → F) :
    (Fin.cons z y : Fin 2 → Fin 3 → F) = ![z, y 0] := by
  ext i : 1
  fin_cases i <;> rfl

theorem w146736 {q m m' : ℕ} (h : m ≤ m') : w929594 q m ≤ w929594 q m' := by
  unfold w929594 w032286
  gcongr

theorem w825715 {F : Type} [Field F] [NumberField F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    (hN : 0 < N)
    (w639332 : w913095 (w023032 Λ G) ≤ w913095 (fun _ : Unit => G) + finrank ℚ F * Real.log N) :
    (w929594 3 (N - 1 + Λ.card) : ℝ) * (w913095 (w023032 Λ G) + finrank ℚ F) ≤
      ((w929594 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (w913095 (fun _ : Unit => G) + finrank ℚ F) := by
  have hh : 0 ≤ w913095 (fun _ : Unit => G) := logHeight_nonneg _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have w463900 : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hN']
  have hcard : N - 1 + Λ.card ≤ N + 2 := by
    have := Λ.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hm : (w929594 3 (N - 1 + Λ.card) : ℝ) ≤ w929594 3 (N + 2) := by exact_mod_cast w146736 hcard
  have h1 : w913095 (w023032 Λ G) + finrank ℚ F ≤
      (N + 1) * (w913095 (fun _ : Unit => G) + finrank ℚ F) := by
    have : (finrank ℚ F : ℝ) * Real.log N ≤ finrank ℚ F * N := mul_le_mul_of_nonneg_left w463900 hd
    nlinarith [mul_nonneg hN'.le hh]
  calc (w929594 3 (N - 1 + Λ.card) : ℝ) * (w913095 (w023032 Λ G) + finrank ℚ F)
      ≤ w929594 3 (N - 1 + Λ.card) * ((N + 1) * (w913095 (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ w929594 3 (N + 2) * ((N + 1) * (w913095 (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = ((w929594 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (w913095 (fun _ : Unit => G) + finrank ℚ F) := by
        push_cast
        ring

end w248077

open w248077 in
theorem w463242 : w248077 := by
  intro w419093 w178182 w711520 w126958 w527068 hCoeff N F _ _ Λ G z q y hG w387345 hΛ hz hq htan hli
  have hN : 0 < N := v065462 hG w387345 hz
  obtain rfl : q = 1 := le_antisymm (w178182 N F Λ G z q y hG w387345 hz htan hli) hq
  refine ⟨rfl, ?_⟩
  have hy : y = fun _ => y 0 := funext fun j => congrArg y (Subsingleton.elim j 0)
  have w286148 : LinearIndependent F ![z, y 0] := by rwa [w239814] at hli
  obtain ⟨c, hc, hzy⟩ := w711520 N F Λ G z (y 0) hG w387345 hz (htan 0) w286148
  have w107972 := w527068 F Λ G z (y 0) c hc hΛ hzy
  rw [← hy] at w107972
  obtain ⟨hhom, w559697⟩ := w126958 N F Λ G hN hG w387345
  have w428092 := w419093 3 (N - 1 + Λ.card) (Fin 3 × Fin 3) F (w023032 Λ G) hhom w559697 z
  have hcast : ((N - 1 + Λ.card : ℕ) : ℝ) = (N : ℝ) - 1 + Λ.card := by
    rw [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
  rw [hcast] at w428092
  linarith [w825715 hN (hCoeff N F Λ G hN hG)]

end w439130.v861911.v084879
