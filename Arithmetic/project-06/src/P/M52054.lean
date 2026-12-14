import P.M63155
import P.M86733

namespace w439130.w906888
open NumberField Polynomial w357961 w439130.D v896959 w439130.D.w980936

private lemma w925522 (a N : ℕ) : (64 : ℝ) * (a + N + 2) ≤ w712640 a N := by
  have h : 64 * (a + N + 2) ≤ w712640 a N := by
    unfold w712640
    have := Nat.le_self_pow (by norm_num : 8 ≠ 0) (a + N + 2)
    omega
  exact_mod_cast h

private lemma w929877 {a N : ℕ} {Λ E h K : ℝ} (ha : 1 ≤ a) (hΛ : 0 ≤ Λ) (hE : 1 ≤ E)
    (hK : 64 * ((a : ℝ) + N + 2) ≤ K) :
    4 * E + 2 ≤ K * (Λ + E) ∧ (N : ℝ) + Λ ≤ K * (Λ + E) ∧ Real.log 2 ≤ K * (Λ + E) ∧
      (N : ℝ) + a * N + Λ + a * (h + 2 * E + 1) ≤ a * (h + K * (Λ + E)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w787675 : 64 ≤ K := by linarith
  have hKN : 2 * (N : ℝ) + 3 ≤ K := by linarith
  have w075212 : 64 * E ≤ K * E := mul_le_mul_of_nonneg_right w787675 (by linarith)
  have w007448 : Λ ≤ K * Λ := le_mul_of_one_le_left hΛ (by linarith)
  have hK1 : K ≤ K * E := le_mul_of_one_le_right (by linarith) hE
  have w768235 : K * (Λ + E) = K * Λ + K * E := by ring
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have s1 : (a : ℝ) * (2 * N + 3) * E ≤ a * K * E := by
    have := mul_le_mul_of_nonneg_left hKN (by linarith : (0 : ℝ) ≤ a)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have s2 : Λ ≤ a * K * Λ := le_mul_of_one_le_left hΛ (by nlinarith)
  have w624511 : (N : ℝ) ≤ a * N := le_mul_of_one_le_left w595136 ha'
  have w886459 : (a : ℝ) * N ≤ a * N * E := le_mul_of_one_le_right (by positivity) hE
  have w407511 : (a : ℝ) ≤ a * E := le_mul_of_one_le_right (by linarith) hE
  have e1 : (a : ℝ) * (h + K * (Λ + E)) = a * h + a * K * Λ + a * K * E := by ring
  have e2 : (a : ℝ) * (2 * N + 3) * E = 2 * (a * N * E) + 2 * (a * E) + a * E := by ring
  rw [e1]
  linarith

theorem w811145 : w478571 w712640 := by
  intro a N F _ _ G s t Λ ha hN hG h1t w167635 w342257
  obtain ⟨x, z, hx0, hz, hxw, hnx, hI⟩ := w833657 t w342257
  obtain ⟨m₀, u₁, w188269, hm0, hrel, w952903⟩ := w275623 x z hx0 hI
  have w767044 : 0 ≤ w351061.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have w400209 : 1 ≤ w697787 F := w602543
  obtain ⟨w246520, w475613, hlm, w510495, w523043⟩ := w252748 t w342257 w643381 w767044 w400209 w666936
    x z m₀ u₁ w188269 hz hxw w952903 hrel
  have hM : (1 : ℝ) ≤ Real.exp (w351061.ht t + 2 * w697787 F + 1) := Real.one_le_exp (by linarith)
  have w755455 : house (x : F) ≤ Real.exp (w351061.ht t + 2 * w697787 F + 1) :=
    (w763970 x).trans (Real.exp_le_exp.2 (by linarith))
  have w926280 : house (z : F) ≤ Real.exp (w351061.ht t + 2 * w697787 F + 1) :=
    (w763970 z).trans (Real.exp_le_exp.2 w475613)
  obtain ⟨y, -, hy0, hyh⟩ := w662913 hG.form (by omega) hG.size w167635 x z hz hM w755455 w926280
  have w331628 := w754498 y hG.nonneg (by linarith) hyh
  obtain ⟨w456038, w475049, w303567, w824431⟩ := w929877 (h := w351061.ht t) ha hG.nonneg w400209 (w925522 a N)
  have w967363 : a * N ≤ w117922 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ v989661 a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (v989661 a N)]
  have w053627 : 2 ≤ w117922 a N := by
    have : 2 ≤ a * N := by nlinarith
    omega
  refine ⟨m₀, ![x, y, z, u₁, w188269], ⟨fun i => ?_, by linarith, fun l => ?_, ?_, ⟨hm0, hx0⟩, ?_⟩⟩
  · fin_cases i
    · refine ⟨(w652689 ha hG.form).trans w967363,
        fun m => (w093264 hG.form hG.nonneg hG.size m).trans w475049, ?_⟩
      show MvPolynomial.eval _ (w118198 G) = 0
      rw [w766086]
      exact hy0
    · refine ⟨?_, fun m => (w044000 m₀ m).trans (by linarith), ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination hrel
  · fin_cases l
    · show w168457 x ≤ 1 * _
      linarith
    · show w168457 y ≤ (a : ℝ) * _
      linarith
    · show w168457 z ≤ 1 * _
      linarith
    · show w168457 u₁ ≤ 1 * _
      linarith
    · show w168457 w188269 ≤ 1 * _
      linarith
  · show _ ≤ w370835 x
    linarith
  · have hΔ := w943885 (w173215 hG.form) (by exact_mod_cast hx0 : (x : F) ≠ 0) h1t
    have hz' : (x : F) * t = (z : F) := by rw [hz, mul_comm]
    rw [hz'] at hΔ
    exact hΔ

end w439130.w906888
