import P.M36312
import P.M75604

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial w884832

section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma w353929 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p : Fin r → A)
    (f : MvPolynomial (Fin r) A) :
    map φ (aeval (fun i => C (p i) + X i) f) = aeval (fun i => C (φ (p i)) + X i) (map φ f) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · ext x : 1; simp [algebraMap_eq]
  · funext i; simp

omit [NumberField F] in
private lemma w914362 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    map (algebraMap (𝓞 F) F) (w576920 s P) =
      aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (Int.castRingHom F) P) := by
  rw [w576920, aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp

private lemma w450639 (n : ℕ) : house (n : F) ≤ n := by
  have := house_intCast (K := F) (n : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this]; simp

end Main

section w656071
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma w911577 (σ : F →ₐ[ℚ] ℂ) (Ψ : MvPolynomial (Fin r) F) (Q : MvPolynomial (Fin
    r) ℚ)
    (w894379 : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν)) :
    map σ.toRingHom (map (algebraMap ℚ F) Q) = ∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ := by
  ext ν
  rw [coeff_map, coeff_map, coeff_sum, w894379]
  simp only [coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, eq_ratCast, w862082]
  rfl

private lemma w999048 (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r)
    ℤ) :
    eval₂ (τ.toRingHom.comp (Int.castRingHom F)) (fun j => σ ((s j : 𝓞 F) : F)) P =
      σ ((aeval s P : 𝓞 F) : F) := by
  have h := eval₂_comp_left (σ.toRingHom.comp (algebraMap (𝓞 F) F)) (algebraMap ℤ (𝓞 F)) s P
  rw [aeval_def]
  have h2 : (σ.toRingHom.comp (algebraMap (𝓞 F) F)).comp (algebraMap ℤ (𝓞 F)) =
      τ.toRingHom.comp (Int.castRingHom F) := RingHom.ext_int _ _
  rw [h2] at h
  exact h.symm

open Classical in
private lemma w974976 (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (w637352 : ∀ i j, Algebra.trace ℚ F (b' i * ((v080867 s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (w541524 : ∀ i, aeval s (Pi i) = v080867 s (c
        i)) :
    constantCoeff (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i)
      (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) = if τ = σ then 1 else 0
          := by
  classical
  rw [w965808, eval_map,
    ← w123767 (fun i => ((v080867 s (c i) : 𝓞 F) : F)) b' w637352 σ τ]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w999048, w541524]
  rfl

omit [NumberField F] in
private lemma w996398 (σ : F →+* ℂ) (p : Fin r → F) (a : (Fin r →₀ ℕ) → F) (S : Finset (Fin
    r →₀ ℕ)) :
    aeval (fun i => C (σ (p i)) + X i) (map σ (∑ μ ∈ S, C (a μ) * ∏ i, (X i - C (p i)) ^ μ i)) =
      ∑ μ ∈ S, monomial μ (σ (a μ)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [map_mul, map_prod, map_pow, map_sub, map_X, map_C, aeval_X, aeval_C, algebraMap_eq,
    add_sub_cancel_left]
  rw [monomial_eq, Finsupp.prod_fintype]
  intro i; simp

private lemma w501859 (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (w637352 : ∀ i j, Algebra.trace ℚ F (b' i * ((v080867 s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (w541524 : ∀ i, aeval s (Pi i) = v080867 s (c i))
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = w407882 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
      ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)
    (Q : MvPolynomial (Fin r) ℚ) (w894379 : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν))
    (μ : Fin r →₀ ℕ) (hμ : μ.degree < m) :
    (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (algebraMap ℚ F) Q)).coeff μ =
      ((η.coeff μ : 𝓞 F) : F) := by
  classical
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply σ.toRingHom.injective
  obtain ⟨T, hT⟩ : ∃ T : MvPolynomial (Fin r) ℂ →+* MvPolynomial (Fin r) ℂ,
      T = (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i) :
        MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ).toRingHom := ⟨_, rfl⟩
  have h1 : σ.toRingHom ((aeval (fun i => C ((s i : 𝓞 F) : F) + X i)
      (map (algebraMap ℚ F) Q)).coeff μ) = (T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ)).coeff μ := by
    rw [← coeff_map, w353929, w911577 σ Ψ Q w894379, hT]
    rfl
  have h2 : T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ) = ∑ τ : F →ₐ[ℚ] ℂ,
      w407882 m (T (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) *
        T (map τ.toRingHom (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
          C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hΨ, map_mul, map_mul, w048596, w048596]
  have hcc : ∀ τ : F →ₐ[ℚ] ℂ, constantCoeff (T (map τ.toRingHom
      (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) = if τ = σ then 1 else 0 := by
    intro τ
    rw [hT]
    exact w974976 σ τ s c b' w637352 Pi w541524
  rw [h1, h2, coeff_sum, Finset.sum_eq_single σ]
  · rw [w712395 m hm (by rw [hcc]; simp) _ μ hμ, hT]
    erw [w996398 σ.toRingHom (fun i => ((s i : 𝓞 F) : F)) (fun μ => ((η.coeff μ : 𝓞 F) :
        F))]
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have h0 : η.coeff μ = 0 := by
        by_contra h'
        exact h (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h', hμ⟩)
      simp [h0]
  · intro τ _ hτ
    rw [w108793 m (by rw [hcc]; simp [hτ]) _ μ hμ]
    simp
  · intro h; exact absurd (Finset.mem_univ σ) h
end w656071

section w991617
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma w528963 (m : ℕ) (s : Fin r → 𝓞 F) (b' : Fin (finrank ℚ F) → F)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (hPi : ∀ i j, (Pi i).degreeOf j ≤ 1)
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = w407882 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
      ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) :
    ∀ ν ∈ Ψ.support, ∀ i, ν i ≤ 3 * m := by
  have w810517 : ∀ i, (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)).degreeOf i ≤ 1 := by
    intro i
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    rw [degreeOf_le_iff]
    intro ν hν
    exact (monomial_le_degreeOf i (support_map_subset _ _ hν)).trans (hPi j i)
  have w950156 : ∀ i, (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
      C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i).degreeOf i ≤ m - 1 := by
    intro i
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun μ hμ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    have h1 : ∀ j, ((X j - C ((s j : 𝓞 F) : F)) ^ μ j : MvPolynomial (Fin r) F).degreeOf i ≤ μ j
        := by
      intro j
      refine (degreeOf_pow_le _ _ _).trans ?_
      have : (X j - C ((s j : 𝓞 F) : F) : MvPolynomial (Fin r) F).degreeOf i ≤ 1 := by
        refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (by rw [degreeOf_C]; omega))
        rw [degreeOf_X]; split_ifs <;> omega
      calc μ j * _ ≤ μ j * 1 := Nat.mul_le_mul_left _ this
        _ = μ j := mul_one _
    calc ∑ j, _ ≤ ∑ j, μ j := Finset.sum_le_sum fun j _ => h1 j
      _ = μ.degree := (v552272 μ).symm
      _ ≤ m - 1 := by have := (Finset.mem_filter.mp hμ).2; omega
  intro ν hν i
  rw [hΨ] at hν
  have h1 := (monomial_le_degreeOf i hν).trans (degreeOf_mul_le i _ _)
  have := w313498 m i (w810517 i)
  have := w950156 i
  omega

private lemma w571621 (ℓ G : ℝ) (hG : 0 < G) (b' : Fin (finrank ℚ F) → F)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ)
    (hPi : ∀ i, w465618 ℓ 1 (Pi i) (2 * G)) :
    w683979 ℓ (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) ≤ 8 * finrank ℚ F * 2 ^ r := by
  refine (w989170 _ _ _).trans ?_
  calc ∑ i, w683979 ℓ (C (b' i) * map (Int.castRingHom F) (Pi i))
      ≤ ∑ _i : Fin (finrank ℚ F), (4 / G) * (2 ^ r * (2 * G)) := by
        refine Finset.sum_le_sum fun i _ => (w194356 _ _ _).trans ?_
        have h1 := w787824 (F := F) ℓ 1 (Pi i) (2 * G) (hPi i)
        have h2 : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
        norm_num at h1
        exact mul_le_mul h2 h1 (w339589 _ _) (div_nonneg (by norm_num) hG.le)
    _ = 8 * finrank ℚ F * 2 ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring

private lemma w460234 (ℓ : ℝ) (m : ℕ) (hm : 1 ≤ m) (L : MvPolynomial (Fin r) F) :
    w683979 ℓ (w407882 m L) ≤ (1 + 2 * w683979 ℓ L) ^ (2 * m - 1) := by
  have w877815 := w339589 ℓ L
  have w126927 : w683979 ℓ (1 - L) ≤ 1 + w683979 ℓ L :=
    (w344605 _ _ _).trans (by linarith [w189084 (F := F) (r := r) ℓ])
  have w943671 := w339589 ℓ (1 - L)
  have w220495 : ∀ k, w683979 ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) *
      ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) ≤
      w683979 ℓ L ^ k * w683979 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) := by
    intro k
    rw [← map_natCast (C : F →+* MvPolynomial (Fin r) F), mul_comm]
    refine (w194356 _ _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul ?_ (w450639 _) (house_nonneg _) (by positivity)
    refine (w072026 _ _ _).trans ?_
    exact mul_le_mul (w986550 _ _ _) (w986550 _ _ _) (w339589 _ _)
      (pow_nonneg (w339589 _ _) _)
  rw [w407882]
  calc _ ≤ ∑ k ∈ Finset.Ico m (2 * m), w683979 ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) *
        ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) := w989170 _ _ _
    _ ≤ ∑ k ∈ Finset.Ico m (2 * m),
        w683979 ℓ L ^ k * w683979 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) :=
        Finset.sum_le_sum fun k _ => w220495 k
    _ ≤ ∑ k ∈ Finset.range (2 * m - 1 + 1),
        w683979 ℓ L ^ k * w683979 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k _ _; positivity
    _ = (w683979 ℓ L + w683979 ℓ (1 - L)) ^ (2 * m - 1) := (add_pow _ _ _).symm
    _ ≤ (1 + 2 * w683979 ℓ L) ^ (2 * m - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _

private lemma w261324 (ℓ B : ℝ) (hB : 0 ≤ B) (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (η : MvPolynomial (Fin r) (𝓞 F))
    (hη : w521189 ℓ m η B) :
    w683979 ℓ (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
      C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤ m ^ r * (2 ^ m * B)
          := by
  refine (w989170 _ _ _).trans ?_
  have hXs : ∀ i, w683979 ℓ (X i - C ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) F) ≤
      2 * Real.exp ℓ := by
    intro i
    refine (w344605 _ _ _).trans ?_
    linarith [w032018 (F := F) ℓ i, w761322 (F := F) (r := r) ℓ ((s i : 𝓞 F) : F), hsF i]
  have w220495 : ∀ μ ∈ η.support.filter (fun μ => μ.degree < m),
      w683979 ℓ (C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤
        2 ^ m * B := by
    intro μ hμ
    have hμm := (Finset.mem_filter.mp hμ).2
    refine (w194356 _ _ _).trans ?_
    have w728137 : w683979 ℓ (∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤
        (2 * Real.exp ℓ) ^ μ.degree := by
      rw [v552272, ← Finset.prod_pow_eq_pow_sum]
      refine (w018285 _ _ _).trans ?_
      exact Finset.prod_le_prod₀ (fun i _ => w339589 _ _) fun i _ =>
        (w986550 _ _ _).trans (pow_le_pow_left₀ (w339589 _ _) (hXs i) _)
    calc house ((η.coeff μ : 𝓞 F) : F) * w683979 ℓ _
        ≤ house ((η.coeff μ : 𝓞 F) : F) * (2 * Real.exp ℓ) ^ μ.degree :=
          mul_le_mul_of_nonneg_left w728137 (house_nonneg _)
      _ = 2 ^ μ.degree * (house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)) := by
          rw [mul_pow, mul_comm ℓ, Real.exp_nat_mul]; ring
      _ ≤ 2 ^ m * B :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hμm.le) (hη μ hμm)
            (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by positivity)
  have hsub : η.support.filter (fun μ => μ.degree < m) ⊆ w790884 r (m - 1) := by
    intro μ hμ
    have hμm := (Finset.mem_filter.mp hμ).2
    refine w069951 fun i => ?_
    have : μ i ≤ μ.degree := by
      rw [v552272]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hcard := (Finset.card_le_card hsub).trans (w753597 (r := r) (m - 1))
  rw [Nat.sub_add_cancel hm] at hcard
  calc _ ≤ ∑ _μ ∈ η.support.filter (fun μ => μ.degree < m), 2 ^ m * B := Finset.sum_le_sum w220495
    _ = (η.support.filter (fun μ => μ.degree < m)).card * (2 ^ m * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m ^ r * (2 ^ m * B) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hB)
        exact_mod_cast hcard

private lemma w217594 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private lemma w798079 (m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (hℓ : 0 ≤ ℓ) (w302672 : ℓ * r ≤ Λ)
    (hr : (r : ℝ) ≤ Λ) (R : MvPolynomial (Fin r) F) (hR : R.support ⊆ w790884 r (3 * m))
    (w914978 : ∀ ν ∈ R.support, ν.degree ≤ r * (3 * m)) (w797648 : ∀ ν, house (R.coeff ν) ≤ 1 / 2) :
    w683979 ℓ (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R) ≤ Real.exp (10 * m * Λ) := by
  refine (w876156 _ _ _).trans ?_
  have hg : ∀ i, w683979 ℓ (C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) F) ≤
      2 * Real.exp ℓ := fun i => (w485813 _ _ _).trans
    (by linarith [w032018 (F := F) ℓ i, w761322 (F := F) (r := r) ℓ ((s i : 𝓞 F) : F),
        hsF i])
  have w310858 : 1 ≤ 2 * Real.exp ℓ := by linarith [Real.one_le_exp hℓ]
  have w220495 : ∀ ν ∈ R.support, house (R.coeff ν) *
      ∏ i, w683979 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ 1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m))
          := by
    intro ν hν
    refine mul_le_mul (w797648 ν) ?_ (Finset.prod_nonneg fun i _ => pow_nonneg (w339589 _ _) _)
      (by norm_num)
    calc ∏ i, w683979 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ ∏ i, (2 * Real.exp ℓ) ^ ν i :=
          Finset.prod_le_prod₀ (fun i _ => pow_nonneg (w339589 _ _) _) fun i _ =>
            pow_le_pow_left₀ (w339589 _ _) (hg i) _
      _ = (2 * Real.exp ℓ) ^ ν.degree := by rw [v552272, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := pow_le_pow_right₀ w310858 (w914978 ν hν)
  have hcard : (R.support.card : ℝ) ≤ (3 * m + 1) ^ r := by
    exact_mod_cast (Finset.card_le_card hR).trans (w753597 _)
  have hA : ((3 * m + 1 : ℝ)) ^ r ≤ Real.exp (3 * m * r) := by
    rw [show (3 * m * r : ℝ) = r * (3 * m) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 * m : ℝ)]) r
  have w347809 : (2 * Real.exp ℓ) ^ (r * (3 * m)) ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have := w217594 (r * (3 * m))
    calc (2 : ℝ) ^ (r * (3 * m)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ)
        ≤ Real.exp ((r * (3 * m) : ℕ)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp (3 * m * r + 3 * m * (ℓ * r)) := by rw [← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
          gcongr
  have hΛ : 0 ≤ Λ := le_trans (Nat.cast_nonneg r) hr
  calc ∑ ν ∈ R.support, house (R.coeff ν) * ∏ i, w683979 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i
      ≤ ∑ w275265 ∈ R.support, 1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m)) := Finset.sum_le_sum w220495
    _ = R.support.card * (1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (3 * m * r) * (1 / 2 * Real.exp (3 * m * r + 3 * m * Λ)) := by
        gcongr
        exact hcard.trans hA
    _ ≤ Real.exp (3 * m * r) * Real.exp (3 * m * r + 3 * m * Λ) := by
        gcongr; linarith [(Real.exp_pos (3 * m * r + 3 * m * Λ)).le]
    _ = Real.exp (6 * m * r + 3 * m * Λ) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (10 * m * Λ) := by
        gcongr
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

private lemma w265542 (m : ℕ) (hm : 1 ≤ m) :
    (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m)) ≤
      Real.exp (30 * m ^ 3 * (r + v436608 F)) := by
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w811978 := w823004 (F := F)
  have w750152 : (2 : ℝ) ≤ v436608 F := by exact_mod_cast w155573 (F := F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w492960 := w217594 r
  have w271595 := w217594 m
  have h32 := w217594 5
  have ha : 1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r ≤ Real.exp (5 + r + v436608 F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F * 2 ^ r := by
      have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    calc 1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r ≤ 2 ^ 5 * (2 ^ r * finrank ℚ F) := by nlinarith
      _ ≤ Real.exp 5 * (Real.exp r * Real.exp (v436608 F)) := by
          gcongr
          · simpa using h32
      _ = Real.exp (5 + r + v436608 F) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have w321871 : (1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r) ^ (2 * m - 1) ≤
      Real.exp (2 * m * (5 + r + v436608 F)) := by
    calc _ ≤ Real.exp (5 + r + v436608 F) ^ (2 * m - 1) := pow_le_pow_left₀ (by positivity) ha _
      _ = Real.exp (((2 * m - 1 : ℕ) : ℝ) * (5 + r + v436608 F)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (2 * m * (5 + r + v436608 F)) := by
          gcongr
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have w670618 : (m : ℝ) ^ r ≤ Real.exp (m * r) := by
    rw [show (m * r : ℝ) = r * m by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  calc (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))
      ≤ Real.exp (v436608 F) * (Real.exp (2 * m * (5 + r + v436608 F)) *
          (Real.exp (m * r) * Real.exp m)) := by
        gcongr
    _ = Real.exp (v436608 F + 2 * m * (5 + r + v436608 F) + m * r + m) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (30 * m ^ 3 * (r + v436608 F)) := by
        gcongr
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have w304552 : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ hm1
        have hmm : (m : ℝ) ≤ m ^ 3 := by nlinarith
        nlinarith
end w991617

theorem w030188 : w828221 := by
  intro hNF F _ _ r m s ℓ Λ B hP hB η hη
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun μ h => absurd h (Nat.not_lt_zero _), fun i => by simp, fun μ => ?_⟩
    have h0 : (0 : MvPolynomial (Fin r) ℤ).coeff μ = 0 := rfl
    rw [h0, Int.cast_zero, abs_zero, zero_mul]
    positivity
  obtain ⟨c, G, hG, ⟨-, b', w637352, hb'⟩, hw⟩ := hP.frame
  have hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ := hP.w671160
  have hlift := (hNF F r 1 1 m s ℓ (2 * G) (2 * G) hsF).2.2
  choose Pi w246418 w541524 using fun i => hlift (c i) (hw i)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : MvPolynomial (Fin r) F,
      Ψ = w407882 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
        ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
          C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin r) ℚ,
    Q = ∑ ν ∈ Ψ.support, monomial ν (Algebra.trace ℚ F (Ψ.coeff ν)) := ⟨_, rfl⟩
  obtain ⟨P, w799076⟩ : ∃ P : MvPolynomial (Fin r) ℤ,
    P = ∑ ν ∈ Ψ.support, monomial ν (round (Algebra.trace ℚ F (Ψ.coeff ν))) := ⟨_, rfl⟩
  have w894379 : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν) := by
    intro ν
    rw [hQ, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, map_zero]
  have hPc : ∀ ν, P.coeff ν = round (Algebra.trace ℚ F (Ψ.coeff ν)) := by
    intro ν
    rw [w799076, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, map_zero, round_zero]
  have w763137 := w528963 m s b' Pi (fun i => (w246418 i).1) η Ψ hΨ
  have w544836 : ∀ ν ∈ Ψ.support, ν.degree ≤ r * (3 * m) := by
    intro ν hν
    rw [v552272]
    calc ∑ i, ν i ≤ ∑ _i : Fin r, 3 * m := Finset.sum_le_sum fun i _ => w763137 ν hν i
      _ = r * (3 * m) := by simp
  have w122429 := hP.size.1
  have w302672 := hP.size.2.1
  have hr : (r : ℝ) ≤ Λ := by
    linarith [hP.size.2.2, w209647 (F := F), w478076 (F := F)]
  have w844059 : w683979 ℓ Ψ ≤
      (1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B)) := by
    rw [hΨ]
    refine (w072026 _ _ _).trans (mul_le_mul ?_ (w261324 ℓ B hB m hm s hsF η hη)
      (w339589 _ _) (by positivity))
    refine (w460234 ℓ m hm _).trans (pow_le_pow_left₀ (by
      have := w339589 ℓ (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)); positivity) ?_ _)
    linarith [w571621 (F := F) (r := r) ℓ G hG b' hb' Pi w246418]
  obtain ⟨R, hR⟩ : ∃ R : MvPolynomial (Fin r) F,
    R = map (algebraMap ℚ F) Q - map (Int.castRingHom F) P := ⟨_, rfl⟩
  have w797648 : ∀ ν, R.coeff ν = ((Q.coeff ν - P.coeff ν : ℚ) : F) := by
    intro ν
    rw [hR, coeff_sub, coeff_map, coeff_map]
    push_cast
    rfl
  have w435232 : R.support ⊆ Ψ.support := by
    intro ν hν
    by_contra h
    apply mem_support_iff.mp hν
    rw [w797648, w894379, hPc, notMem_support_iff.mp h]
    simp
  have w119047 : ∀ ν, house (R.coeff ν) ≤ 1 / 2 := by
    intro ν
    rw [w797648]
    refine (w268413 _).trans ?_
    rw [hPc, ← w894379]
    have := abs_sub_round (Q.coeff ν)
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h' ⊢
    exact h'
  have hTR := w798079 m s ℓ Λ hsF w122429 w302672 hr R
    (fun ν hν => w069951 (w763137 ν (w435232 hν))) (fun ν hν => w544836 ν (w435232 hν)) w119047
  refine ⟨P, fun μ hμ => ?_, ⟨fun i => ?_, fun ν => ?_⟩⟩
  · have hcoe : (((η - w576920 s P).coeff μ : 𝓞 F) : F) =
        (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R).coeff μ := by
      rw [coeff_sub, hR, map_sub, coeff_sub,
        w501859 m hm s c b' w637352 Pi w541524 η Ψ hΨ Q w894379 μ hμ, ← w914362, coeff_map]
      push_cast
      rfl
    rw [hcoe]
    exact (w657677 _ _ _).trans hTR
  · rw [degreeOf_le_iff]
    intro ν hν
    refine (w763137 ν ?_ i).trans (by omega)
    by_contra h
    apply mem_support_iff.mp hν
    rw [hPc, notMem_support_iff.mp h, map_zero, round_zero]
  · by_cases hν : ν ∈ Ψ.support
    · rw [hPc]
      have hq := w637302 (Ψ.coeff ν)
      have w764905 : |((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| ≤
          |((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ)| + 1 / 2 := by
        have h1 := abs_sub_round (Algebra.trace ℚ F (Ψ.coeff ν))
        have h2 : |((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ) -
            ((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| ≤ 1 / 2 := by
          have w860464 := (Rat.cast_le (K := ℝ)).mpr h1
          push_cast at w860464
          exact w860464
        have h3 := abs_sub_abs_le_abs_sub ((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)
          ((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ)
        rw [abs_sub_comm] at h3
        linarith
      have hN := (w657677 ℓ Ψ ν).trans w844059
      have w354342 : Real.exp (ℓ * ν.degree) ≤ Real.exp (3 * m * Λ) := by
        apply Real.exp_le_exp.mpr
        have h1 : (ν.degree : ℝ) ≤ r * (3 * m) := by exact_mod_cast w544836 ν hν
        calc ℓ * ν.degree ≤ ℓ * (r * (3 * m)) := mul_le_mul_of_nonneg_left h1 w122429
          _ = 3 * m * (ℓ * r) := by ring
          _ ≤ 3 * m * Λ := by gcongr
      have hK := w265542 (F := F) (r := r) m hm
      have w076856 := Real.exp_pos (ℓ * ν.degree)
      have w152520 := house_nonneg (Ψ.coeff ν)
      calc |((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| * Real.exp (ℓ * ν.degree)
          ≤ (finrank ℚ F * house (Ψ.coeff ν) + 1 / 2) * Real.exp (ℓ * ν.degree) :=
            mul_le_mul_of_nonneg_right (by linarith) w076856.le
        _ = finrank ℚ F * (house (Ψ.coeff ν) * Real.exp (ℓ * ν.degree)) +
            1 / 2 * Real.exp (ℓ * ν.degree) := by ring
        _ ≤ finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B))) +
            1 / 2 * Real.exp (3 * m * Λ) := by gcongr
        _ = (finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))) * B +
            1 / 2 * Real.exp (3 * m * Λ) := by ring
        _ ≤ Real.exp (30 * m ^ 3 * (r + v436608 F)) * B + Real.exp (3 * m * Λ) := by
            gcongr
            linarith [Real.exp_pos (3 * m * Λ)]
    · rw [hPc, notMem_support_iff.mp hν, map_zero, round_zero, Int.cast_zero, abs_zero, zero_mul]
      positivity

end w439130.w906888
