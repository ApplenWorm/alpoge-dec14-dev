import P.M84576
import P.M75144
import P.M97386
import P.M91635

noncomputable section
namespace w439130.D
open NumberField Polynomial Module w439130.D.w980936

def w322994 (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

theorem w949185 (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ w322994 a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ w322994 a N d ∧
    (d : ℝ) + 2 ≤ w322994 a N d ∧ (N : ℝ) + 1 ≤ w322994 a N d ∧
    (2 : ℝ) ≤ w322994 a N d := by
  have hK : (w322994 a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    unfold w322994; push_cast; ring
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set S : ℝ := (a : ℝ) * N + d + 2 with hS
  have hS2 : 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                         linarith
  have hSd : (d : ℝ) + 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                                   linarith
  have w619914 : (N : ℝ) + 1 ≤ S := by linarith
  have w578794 : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  rw [hK]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem w776443 {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (w573381 : v ≤ h + c * Y) : v ≤ 1 * (h + K * Y) := by
  have := mul_le_mul_of_nonneg_right hc hY
  linarith

theorem w228102 {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (w741369 : Λ ≤ Y) (w790653 : N + a * N ≤ 2 * S)
    (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) : N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have w597482 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  have hA : S ≤ a * Y * S := le_mul_of_one_le_left hS w597482
  have hB : Y ≤ a * Y := le_mul_of_one_le_left (by linarith) ha
  have hC : a * Y * (2 * S + 3) ≤ a * Y * K := mul_le_mul_of_nonneg_left hK (by linarith)
  nlinarith

theorem w326318 : w411758 w322994 := by
  intro a N d F _ _ hd w452882 s' t' Λ hΛ ha hN w736285 w344235 w254759 h1t w167635 w342257
  subst hd
  have w110546 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have w579870 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have w108873 : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have w396579 : w439130.v896959.w627752 F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by unfold w439130.v896959.w627752; linarith
  have w741369 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  generalize w850221 : 1 + Λ + Real.log |(discr F : ℝ)| = Y at w396579 w108873 w741369 ⊢
  have w722820 : 1 ≤ Y := by rw [← w850221]; linarith
  have w597482 : 0 ≤ Y := by linarith
  obtain ⟨w818866, w451517, w962620, w749756, w475049⟩ := w949185 a N (finrank ℚ F) ha
  generalize w423438 : (w322994 a N (finrank ℚ F) : ℝ) = K at w818866 w451517 w962620 w749756 w475049 ⊢
  have w289126 : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right w475049 w597482
  have hh : 0 ≤ w351061.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have w588376 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨z₀, x₀, hx0, hzx, w246520, w475613, -, w374197, hm⟩ :=
    w439130.F.w133786 w439130.F.w694273 w439130.F.w558565 w439130.F.w220073 F t' (Real.log 2)
      w588376 (fun w => by rw [Real.exp_log two_pos]; exact w342257 w)
  generalize w736681 : w351061.ht t' = h at hh w246520 w475613 w374197 ⊢
  have hxF : (x₀ : F) ≠ 0 := by exact_mod_cast hx0
  have hxh : house (x₀ : F) ≤ Real.exp (h + Y) :=
    (w763970 x₀).trans (Real.exp_le_exp.2 (by linarith))
  have w355847 : house (z₀ : F) ≤ Real.exp (h + 2 * Y) :=
    (w763970 z₀).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z₀, x₀} with w414730
  have hI : I ≠ ⊥ := by
    intro hbot
    have : x₀ ∈ I := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at this
    exact hx0 this
  have w578897 : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.2 (fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))
  set m₀ : 𝓞 F := (Ideal.absNorm I : 𝓞 F) with w910794
  have w952247 : ((m₀ : 𝓞 F) : F) = (Ideal.absNorm I : F) := by simp [w910794]
  have w815892 : house ((m₀ : 𝓞 F) : F) = Ideal.absNorm I := by
    rw [w952247]
    have := house_intCast (K := F) (Ideal.absNorm I : ℤ)
    simpa using this
  have w879496 : (finrank ℚ F : ℝ) * w439130.v896959.w627752 F ≤ finrank ℚ F * Y := mul_le_mul_of_nonneg_left w396579 w579870
  have w371883 : house ((m₀ : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [w815892]
    have hpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast w578897
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (hm.trans w879496)
  have w040502 : m₀ ≠ 0 := by
    intro h0
    have := congrArg (fun w : 𝓞 F => (w : F)) h0
    simp only [w952247, map_zero] at this
    have w713276 : (Ideal.absNorm I : F) ≠ 0 := by exact_mod_cast (show Ideal.absNorm I ≠ 0 by omega)
    exact w713276 (by simpa using this)
  have hN1 := w439130.F.w315140.w630491 x₀ hx0
  have w753081 : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x₀ : ℤ) : ℝ)| := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ w374197)
    have e : (finrank ℚ F : ℝ) * (h - Real.log 2) = finrank ℚ F * h - finrank ℚ F * Real.log 2 := by ring
    have := mul_le_mul_of_nonneg_left w203211 w579870
    linarith
  obtain ⟨u₁, w188269, hrel, hu₂, hu₁⟩ := w837068 x₀ z₀ m₀ hx0 hh w108873 hxh w355847 w371883 w753081
    (Ideal.absNorm_mem I)
  have hM : (1 : ℝ) ≤ Real.exp (h + 2 * Y) := Real.one_le_exp (by linarith)
  obtain ⟨y, w726112, hy0, hyh⟩ := w662913 w736285 (by omega) w344235 w167635 x₀ z₀ hzx hM
    (hxh.trans (Real.exp_le_exp.2 (by linarith))) w355847
  have w967363 : a * N ≤ w117922 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ v989661 a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (v989661 a N)]
  have w352744 : w117922 a N ≤ w040448 a N (finrank ℚ F) := by
    unfold w040448
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have w288413 : 2 ≤ w040448 a N (finrank ℚ F) := by
    have : 2 ≤ a * N := by nlinarith
    omega
  have w159769 : w439130.v023688 (Algebra.norm ℤ x₀) = w439130.F.w370835 x₀ := by
    unfold w439130.v023688 w439130.F.w370835
    rw [max_eq_right hN1]
  have w913212 : Real.log 2 ≤ K * Y := by linarith
  refine ⟨m₀, ![x₀, y, z₀, u₁, w188269], fun i => ?_, ?_, fun l => ?_, ?_, ?_, w040502, hx0, ?_⟩
  · fin_cases i
    · refine ⟨(w652689 ha w736285).trans (w967363.trans w352744), fun m => ?_, ?_⟩
      · have hc : ∀ i m, house (((w452882.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := by
          intro i m
          have h1 := w344235 i m
          rw [Real.log_le_iff_le_exp (by positivity)] at h1
          exact (le_max_right _ _).trans h1
        have hb := w216068 w736285 (Real.exp_pos Λ).le hc m
        have hb' : house (((w118198 w452882).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
          refine hb.trans ?_
          rw [Real.exp_add]
          gcongr
          linarith [Real.add_one_le_exp (N : ℝ)]
        refine (w212577 _ (by positivity) hb').trans ?_
        have w381300 : (N : ℝ) ≤ N * Y := le_mul_of_one_le_right (by positivity) w722820
        have w076243 : ((N : ℝ) + 1) * Y ≤ K * Y := mul_le_mul_of_nonneg_right w749756 w597482
        have e : ((N : ℝ) + 1) * Y = N * Y + Y := by ring
        linarith
      · show MvPolynomial.eval _ (w118198 w452882) = 0
        rw [w766086]
        exact hy0
    · refine ⟨?_, fun m => ?_, ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · have w716333 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
        have w477127 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
            𝓞 F)) : F) ≤ 1 := by
          intro i j
          classical
          rw [MvPolynomial.coeff_X_mul']
          split_ifs
          · rw [MvPolynomial.coeff_X']
            split_ifs
            · simpa using w716333.le
            · simp [NumberField.house]
          · simp [NumberField.house]
        have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            house ((m₀ : 𝓞 F) : F) := by
          classical
          rw [MvPolynomial.coeff_C]
          split_ifs
          · exact le_rfl
          · simp [NumberField.house, house_nonneg]
        have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
            MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
          push_cast
          have w694113 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have e0 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          have w033666 : 3 * Real.exp (finrank ℚ F * Y) ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) :=
            mul_le_mul_of_nonneg_right w694113 (Real.exp_pos _).le
          calc _ ≤ house _ + house _ + house _ := by
                refine (w842730 _ _).trans ?_
                gcongr
                exact w842730 _ _
            _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, w477127 3 0, w477127 4 2]
            _ ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) := by linarith
            _ = Real.exp (finrank ℚ F * Y + 2) := by rw [← Real.exp_add, add_comm]
        show w439130.v896959.w168457 _ ≤ _
        refine (w212577 _ (by positivity) hb).trans ?_
        have := mul_le_mul_of_nonneg_right w962620 w597482
        have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
        linarith
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination -hrel
  · refine (w212577 _ (by positivity) w371883).trans ?_
    have := mul_le_mul_of_nonneg_right w962620 w597482
    have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
    linarith
  · fin_cases l
    · show w439130.v896959.w168457 x₀ ≤ 1 * _
      linarith
    · show w439130.v896959.w168457 y ≤ (a : ℝ) * _
      have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
        have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
        have w694113 : Real.exp (h + 2 * Y) ^ a = Real.exp (a * (h + 2 * Y)) := (Real.exp_nat_mul _ _).symm
        rw [w694113]
        calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by gcongr
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      refine (w212577 _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
      exact w228102 ha' w722820 w741369 (S := (a : ℝ) * N + finrank ℚ F + 2) (by linarith) (by positivity) w818866
    · show w439130.v896959.w168457 z₀ ≤ 1 * _
      linarith
    · show w439130.v896959.w168457 u₁ ≤ 1 * _
      exact w776443 w597482 w451517 (w212577 _ (by positivity) hu₁)
    · show w439130.v896959.w168457 w188269 ≤ 1 * _
      exact w776443 w597482 (by linarith) (w212577 _ (by positivity) hu₂)
  · show _ ≤ w439130.v023688 (Algebra.norm ℤ x₀)
    rw [w159769]
    refine le_trans ?_ w374197
    exact mul_le_mul_of_nonneg_left (by linarith) w579870
  · show w439130.v023688 (Algebra.norm ℤ x₀) ≤ _
    rw [w159769]
    refine (w439130.F.w315140.w561784 x₀ hx0).2.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) w579870
  · have hΔ := w943885 (w173215 w736285) hxF h1t
    have hz : (x₀ : F) * t' = (z₀ : F) := by rw [hzx, mul_comm]
    rw [hz] at hΔ
    exact hΔ

end w439130.D
