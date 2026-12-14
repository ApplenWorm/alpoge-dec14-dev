import P.M03822

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497
open scoped Polynomial AlgebraicGeometry

open w014353 in
theorem w216032 : v462320 → w866591 := by
  intro hC L _ ι _ G δ t H v ht hH w573381
  classical
  let w : ι → (Fin δ → Option (Option (Fin G))) → 𝓞 L := fun i m => ⟨v i m, ((w573381 i).2 m).1⟩
  have hw : ∀ i m, house (algebraMap (𝓞 L) L (w i m)) ≤ Real.exp H := fun i m => ((w573381 i).2 m).2
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin G) (w983567 L)) :=
    MvPolynomial.map_injective _ w648954
  have hrel : ∀ i, v748800 (v i) = (v489398 (w i)).map (MvPolynomial.map (w983567 L)) := by
    intro i
    rw [w096168, w426141]
    rfl
  set P : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => v489398 (w i)
  have w513159 : ∀ i, 1 ≤ (P i).natDegree := by
    intro i
    have := (w573381 i).1.1
    rwa [hrel i, Polynomial.natDegree_map_eq_of_injective hinj] at this
  have w849476 : ∀ i, (P i).natDegree ≤ δ := fun i => w012706 _
  have hP0 : ∀ i, P i ≠ 0 := fun i => Polynomial.ne_zero_of_natDegree_gt (w513159 i)
  set l : ι → MvPolynomial (Fin G) (𝓞 L) := fun i => (P i).leadingCoeff
  set Φ : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => (P i).integralNormalization
  set r : ι → MvPolynomial (Fin G) (𝓞 L) :=
    fun i => (Φ i).resultant (Polynomial.derivative (Φ i))
  have w308160 : ∀ i, l i ≠ 0 := fun i => Polynomial.leadingCoeff_ne_zero.mpr (hP0 i)
  have hr0 : ∀ i, r i ≠ 0 := fun i =>
    w284663 _ (by rw [← hrel i]; exact (w573381 i).1)
  have w469143 : ∀ i, (Φ i).natDegree = (P i).natDegree :=
    fun i => Polynomial.natDegree_integralNormalization
  have w879903 : ∀ i, (Polynomial.derivative (Φ i)).natDegree ≤ δ :=
    fun i => (Polynomial.natDegree_derivative_le _).trans (by rw [w469143]; have := w849476 i; omega)
  set D : ℕ := Fintype.card ι * (δ + 2 * δ * (δ + δ * δ)) with hD
  set Q := ∏ i, l i * r i with w880091
  have w307765 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (w308160 i) (hr0 i)
  have w860004 : ∀ i k, ((Φ i).coeff k).totalDegree ≤ δ + δ * δ := fun i k =>
    w009752 _ (fun k => w792769 _ k) (w849476 i) k
  have w946606 : Q.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (l i * r i).totalDegree ≤ ∑ _i : ι, (δ + 2 * δ * (δ + δ * δ)) := by
          refine Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ?_)
          · exact w792769 _ _
          · refine (w891738 _ _ _ _ (δ + δ * δ) (w860004 i)
              (w454880 _ _ (w860004 i))).trans ?_
            have h1 := w879903 i
            have h2 : (Φ i).natDegree ≤ δ := by rw [w469143]; exact w849476 i
            have : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by omega
            calc _ ≤ 2 * δ * (δ + δ * δ) := Nat.mul_le_mul_right _ this
              _ = _ := rfl
      _ = D := by simp [hD]
  obtain ⟨u₀, w407711, w659561⟩ := v950857 Q w307765 D w946606
  have w733266 : Fintype.card ι ≤ t := by omega
  have w974696 : δ ≤ t := by omega
  have w449538 : G ≤ t := by omega
  have w262778 : finrank ℚ L ≤ t := by omega
  set M : ℝ := (t : ℝ) + 2 with hM
  have w696391 : (D : ℝ) ≤ M ^ 5 := by
    have : D ≤ t * (t + 2 * t * (t + t * t)) := by
      rw [hD]
      exact Nat.mul_le_mul w733266 (by gcongr)
    calc (D : ℝ) ≤ ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ M ^ 5 := by
        have : 0 ≤ M ^ 5 - ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by
          rw [hM]; push_cast; ring_nf; positivity
        linarith
  have hN1 : (1 : ℝ) ≤ M ^ 5 :=
    one_le_pow₀ (by rw [hM]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hu : ∀ j, |(u₀ j : ℝ)| ≤ M ^ 5 := by
    intro j
    rw [abs_of_nonneg (by exact_mod_cast (w407711 j).1)]
    exact (show ((u₀ j : ℤ) : ℝ) ≤ D by exact_mod_cast (w407711 j).2).trans w696391
  set B₀ : ℝ := ((G : ℝ) + 2) ^ δ * Real.exp H * (M ^ 5) ^ δ
  have w209255 : 1 ≤ B₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_exp hH)) (one_le_pow₀ hN1)
  set E : ℝ := ((δ : ℝ) + 1) * B₀ ^ δ
  have w400209 : 1 ≤ E := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ w209255)
  set H' : ℝ := M ^ 6 * (1 + H) with w837062
  have hbound : ((2 * δ).factorial : ℝ) * E ^ (2 * δ) ≤ Real.exp H' :=
    w575994 t δ G w974696 w449538 H (M ^ 5) hH hN1 le_rfl
  have w248363 : ∀ i k, house (w435582 L u₀ ((P i).coeff k)) ≤ B₀ := fun i k =>
    w890494 u₀ (w i) H (M ^ 5) hN1 hu (hw i) k
  have w009612 : ∀ i k, house (w435582 L u₀ ((Φ i).coeff k)) ≤ B₀ ^ δ := fun i k =>
    w237246 u₀ _ B₀ w209255 (w248363 i) (w513159 i) (w849476 i) k
  have hl : ∀ i, house (w435582 L u₀ (l i)) ≤ Real.exp H' := by
    intro i
    have hδ1 : 1 ≤ δ := (w513159 i).trans (w849476 i)
    calc house (w435582 L u₀ (l i)) ≤ B₀ := w248363 i _
      _ ≤ B₀ ^ δ := le_self_pow₀ w209255 (by omega)
      _ ≤ E := le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ E ^ (2 * δ) := le_self_pow₀ w400209 (by omega)
      _ ≤ ((2 * δ).factorial : ℝ) * E ^ (2 * δ) :=
        le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      _ ≤ _ := hbound
  have hr : ∀ i, house (w435582 L u₀ (r i)) ≤ Real.exp H' := by
    intro i
    have w567025 : (Φ i).natDegree ≤ δ := by rw [w469143]; exact w849476 i
    have e : w435582 L u₀ (r i) = ((Φ i).map (w435582 L u₀)).resultant
        ((Polynomial.derivative (Φ i)).map (w435582 L u₀)) (Φ i).natDegree
        (Polynomial.derivative (Φ i)).natDegree := by
      rw [Polynomial.resultant_map_map]
    rw [e]
    refine (w039800 _ _ _ _ E (by linarith) (fun k => ?_) (fun k => ?_)).trans ?_
    · rw [Polynomial.coeff_map]
      exact (w009612 i k).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · rw [Polynomial.coeff_map]
      refine (w445327 u₀ _ _ (by positivity) (w009612 i) w567025 k).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine le_trans ?_ hbound
      have hs : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by
        have := w879903 i; omega
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hs) (pow_le_pow_right₀ w400209 hs)
        (by positivity) (by positivity)
  let y : ι ⊕ ι → L := Sum.elim (fun i => w435582 L u₀ (l i)) (fun i => w435582 L u₀ (r i))
  have hy : ∀ k, IsIntegral ℤ (y k) ∧ house (y k) ≤ Real.exp H' := by
    rintro (i | i)
    · exact ⟨RingOfIntegers.isIntegral_coe _, hl i⟩
    · exact ⟨RingOfIntegers.isIntegral_coe _, hr i⟩
  have w231329 : 0 ≤ H' := by positivity
  obtain ⟨n, w143865, w998374, w658346⟩ := (hC L (ι ⊕ ι) y).2 H' w231329 hy
  have w713276 : ∀ i, w435582 L u₀ (l i) ≠ 0 ∧ w435582 L u₀ (r i) ≠ 0 := by
    intro i
    have h := Finset.prod_ne_zero_iff.mp (by rwa [w880091, map_prod] at w659561) i (Finset.mem_univ _)
    rw [map_mul] at h
    have w373106 := IsFractionRing.injective (𝓞 L) L
    exact ⟨(map_ne_zero_iff _ w373106).mpr (left_ne_zero_of_mul h),
      (map_ne_zero_iff _ w373106).mpr (right_ne_zero_of_mul h)⟩
  refine ⟨u₀, n, w143865, ?_, fun i => ?_⟩
  · refine w998374.trans ?_
    rw [Fintype.card_sum]
    have h1 : ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) ≤ 2 * t := by
      exact_mod_cast (by omega : Fintype.card ι + Fintype.card ι ≤ 2 * t)
    have h2 : (finrank ℚ L : ℝ) ≤ t := by exact_mod_cast w262778
    have h3 : 2 * (t : ℝ) * t ≤ M ^ 3 := by
      have : 0 ≤ M ^ 3 - 2 * (t : ℝ) * t := by rw [hM]; ring_nf; positivity
      linarith
    calc ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) * (finrank ℚ L * H')
        ≤ (2 * t) * (t * H') := by gcongr
      _ = (2 * t * t) * M ^ 6 * (1 + H) := by rw [w837062]; ring
      _ ≤ M ^ 3 * M ^ 6 * (1 + H) := by gcongr
      _ = (t + 2) ^ 9 * (1 + H) := by rw [hM]; ring
  · rw [hrel i, Polynomial.leadingCoeff_map_of_injective hinj,
      Polynomial.integralNormalization_map _ _ ((map_ne_zero_iff _ hinj).mpr (w308160 i))]
    obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (Φ i)
      (Polynomial.derivative (Φ i)) le_rfl le_rfl (Or.inl (by rw [w469143]; have := w513159 i; omega))
    refine ⟨(Polynomial.monic_integralNormalization (hP0 i)).map _, ?_,
      ⟨w481292 _, fun k => by rw [Polynomial.coeff_map]; exact w481292 _⟩, ?_,
      ⟨p.map (MvPolynomial.map (w983567 L)), q.map (MvPolynomial.map (w983567 L)),
        MvPolynomial.map (w983567 L) (r i), fun k => ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · exact Polynomial.natDegree_map_le.trans
        (by rw [Polynomial.natDegree_integralNormalization]; exact w849476 i)
    · rw [w827164]
      exact w658346 (Sum.inl i) (w713276 i).1
    · rw [Polynomial.coeff_map]; exact w481292 _
    · rw [Polynomial.coeff_map]; exact w481292 _
    · have := congrArg (Polynomial.map (MvPolynomial.map (w983567 L))) e
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
      rw [Polynomial.derivative_map, ← this]
      ring
    · rw [w827164]
      exact w658346 (Sum.inr i) (w713276 i).2

end w595962.v274497
