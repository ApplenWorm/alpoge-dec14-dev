import P.M90266
import P.M41860
import P.M34463
import P.M64882

noncomputable section

namespace w403962.w897473

open NumberField Polynomial Module w357961 w439130 w439130.D

def w322994 (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

private theorem w949185 (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ w322994 a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ w322994 a N d ∧
    (d : ℝ) + 2 ≤ w322994 a N d ∧ (N : ℝ) + 1 ≤ w322994 a N d ∧
    (2 : ℝ) ≤ w322994 a N d := by
  have hN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left N.cast_nonneg (by exact_mod_cast ha)
  have w317364 : (d : ℝ) + 2 ≤ a * N + d + 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have w790653 : (N : ℝ) + 1 ≤ a * N + d + 2 := by linarith [d.cast_nonneg (α := ℝ)]
  have hK : (w322994 a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    simp [w322994]
  rw [hK]
  generalize (a : ℝ) * N + d + 2 = S at w317364 w790653 ⊢
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hS : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem w585938 {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (w573381 : v ≤ h + c * Y) :
    v ≤ 1 * (h + K * Y) := by
  nlinarith

private theorem w836642 {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (w741369 : Λ ≤ Y)
    (w790653 : N + a * N ≤ 2 * S) (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) :
    N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have w956776 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ a * Y)]

private theorem w422850 {R : Type} [CommRing R] [Nontrivial R] (m : R) :
    (MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) R).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  all_goals exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem w707045 {F : Type} [Field F] [NumberField F] (m : 𝓞 F)
    (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤
      house (m : F) + 2 := by
  have w477127 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X]
    split_ifs <;> simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤
      house (m : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs <;> simp [NumberField.house]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  push_cast
  refine (w842730 _ _).trans ?_
  linarith [w842730 (((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F)
    (((MvPolynomial.X 3 * MvPolynomial.X 0 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F),
    w477127 3 0, w477127 4 2]

theorem w643708 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N →
      w603371 a N w452882 →
      (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
      MvPolynomial.eval ![1, t'] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
      (w569867 w452882).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 →
      (∀ w : InfinitePlace F, w t' ≤ 2) →
      ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
        (∀ i, (w611698 w452882 m0 i).totalDegree ≤ w231904 a N d ∧
          (∀ m, Real.log (max 1 (house (((w611698 w452882 m0 i).coeff m : 𝓞 F) : F))) ≤
            w322994 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
          MvPolynomial.eval z (w611698 w452882 m0 i) = 0) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤
          w322994 a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
          w303618 a l *
            (w351061.ht t' + w322994 a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
        (d : ℝ) *
            (w351061.ht t' - w322994 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤
          w439130.v023688 (Algebra.norm ℤ (z 0)) ∧
        w439130.v023688 (Algebra.norm ℤ (z 0)) ≤
          (d : ℝ) *
            (w351061.ht t' + w322994 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
          (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 := by
  intro a N d F _ _ hd w452882 s' t' Λ hΛ ha hN hG hc _ h₁ w167635 ht
  subst hd
  have w579870 : (0 : ℝ) ≤ finrank ℚ F := (finrank ℚ F).cast_nonneg
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have w396579 : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have w741369 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have w970660 : v896959.w627752 F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by
    unfold v896959.w627752; linarith
  generalize 1 + Λ + Real.log |(discr F : ℝ)| = Y at w396579 w741369 w970660 ⊢
  have hY : 1 ≤ Y := by linarith
  obtain ⟨w818866, w451517, w962620, w749756, w475049⟩ := w949185 a N (finrank ℚ F) ha
  generalize (w322994 a N (finrank ℚ F) : ℝ) = K at w818866 w451517 w962620 w749756 w475049 ⊢
  have w289126 : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right w475049 (by linarith)
  have w144191 : (finrank ℚ F + 2) * Y ≤ K * Y := mul_le_mul_of_nonneg_right w962620 (by linarith)
  have hh : 0 ≤ w351061.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have w203211 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨z, x, hx, hzx, w246520, w475613, -, w374197, hm⟩ :=
    w525494.w207176 t'
      (Real.log 2) (Real.log_nonneg one_le_two) (fun w => by rw [Real.exp_log two_pos]; exact ht w)
  generalize w351061.ht t' = h at hh w246520 w475613 w374197 ⊢
  have hxh : house (x : F) ≤ Real.exp (h + Y) :=
    (w763970 x).trans (Real.exp_le_exp.2 (by linarith))
  have w355847 : house (z : F) ≤ Real.exp (h + 2 * Y) :=
    (w763970 z).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z, x}
  have hI : Ideal.absNorm I ≠ 0 := fun h0 =>
    hx <| (Ideal.mem_bot).1 <| Ideal.absNorm_eq_zero_iff.1 h0 ▸ Ideal.subset_span (by simp)
  have hm₀ : house ((Ideal.absNorm I : 𝓞 F) : F) = Ideal.absNorm I := by
    simpa using house_intCast (K := F) (Ideal.absNorm I : ℤ)
  have w371883 : house ((Ideal.absNorm I : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hm₀, ← Real.exp_log (by positivity : (0 : ℝ) < Ideal.absNorm I)]
    exact Real.exp_le_exp.2 (hm.trans (mul_le_mul_of_nonneg_left w970660 w579870))
  have hN1 := w960799.w239066 hx
  have w753081 : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log (one_pos.trans_le hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ w374197)
    nlinarith [mul_le_mul_of_nonneg_left w203211 w579870]
  obtain ⟨u₁, w188269, hrel, hu₂, hu₁⟩ :=
    w837068 x z _ hx hh w396579 hxh w355847 w371883 w753081 (Ideal.absNorm_mem I)
  obtain ⟨y, -, hy0, hyh⟩ := w662913 hG (by omega) hc w167635 x z hzx
    (Real.one_le_exp (by linarith)) (hxh.trans (Real.exp_le_exp.2 (by linarith))) w355847
  have w352744 : a * N ≤ w231904 a N (finrank ℚ F) := by
    have : a * N ≤ w427858 a N := by
      unfold w427858
      nlinarith [Nat.zero_le (w687239 a N), Nat.le_mul_of_pos_right (a * N) (by positivity :
        0 < a * N ^ 3)]
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have w288413 : 2 ≤ w231904 a N (finrank ℚ F) := le_trans (by nlinarith) w352744
  have w159769 : w439130.v023688 (Algebra.norm ℤ x) = w525494.w370835 x := by
    rw [w439130.v023688, w525494.w370835, max_eq_right hN1]
  have w827815 : ∀ i m, house (((w452882.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hc i m))
  refine ⟨Ideal.absNorm I, ![x, y, z, u₁, w188269], fun i => ?_, ?_, fun l => ?_, ?_, ?_,
    by exact_mod_cast hI, hx, ?_⟩
  · fin_cases i
    · refine ⟨(w652689 ha hG).trans w352744,
        fun m => ?_, by simpa [w611698, w766086]⟩
      have hb : house (((w263850 w452882).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
        refine (w216068 hG (Real.exp_pos Λ).le w827815 m).trans ?_
        rw [Real.exp_add]
        gcongr
        linarith [Real.add_one_le_exp (N : ℝ)]
      refine (w212577 _ (by positivity) hb).trans ?_
      linarith [mul_le_mul_of_nonneg_right w749756 (by linarith : 0 ≤ Y),
        le_mul_of_one_le_right N.cast_nonneg hY]
    · refine ⟨(w422850 _).trans (by omega), fun m => ?_, ?_⟩
      · have hb : house (((w611698 w452882 (Ideal.absNorm I : 𝓞 F) 1).coeff m : 𝓞 F) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          refine (w707045 _ m).trans ?_
          have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have h1 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          rw [Real.exp_add]
          linarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ Real.exp (finrank ℚ F * Y))]
        refine (w212577 _ (by positivity) hb).trans ?_
        linarith
      · simp [w611698]
        linear_combination -hrel
  · refine (w212577 _ (by positivity) w371883).trans ?_
    linarith
  · fin_cases l
    · change v896959.w168457 x ≤ 1 * _
      linarith
    · change v896959.w168457 y ≤ (a : ℝ) * _
      have hb : house (y : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        rw [← Real.exp_nat_mul]
        calc (N : ℝ) * ((a * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by
              gcongr
              · linarith [Real.add_one_le_exp (N : ℝ)]
              · exact Real.add_one_le_exp _
          _ = _ := by simp only [← Real.exp_add]; ring_nf
      refine (w212577 _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact w836642 ha' hY w741369 (S := (a : ℝ) * N + finrank ℚ F + 2)
        (by nlinarith) (by positivity) w818866
    · change v896959.w168457 z ≤ 1 * _
      linarith
    · exact w585938 (by linarith) w451517 (w212577 _ (by positivity) hu₁)
    · exact w585938 (by linarith) (by linarith) (w212577 _ (by positivity) hu₂)
  · change _ ≤ w439130.v023688 (Algebra.norm ℤ x)
    rw [w159769]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) w579870) w374197
  · change w439130.v023688 (Algebra.norm ℤ x) ≤ _
    rw [w159769]
    exact (w525494.w408138 x hx).2.trans
      (mul_le_mul_of_nonneg_left (by linarith) w579870)
  · simpa [hzx, mul_comm] using w943885 (w173215 hG) (by exact_mod_cast hx) h₁

end w403962.w897473
