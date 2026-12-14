module
public import P.M13879

noncomputable section

namespace w439130.w611278

open NumberField Height MvPolynomial IsDedekindDomain Module

private lemma w160270 {L : Type} [Field L] [NumberField L] (n : ℤ) :
    logHeight₁ (n : L) ≤ finrank ℚ L * Real.log |(n : ℝ)| := by
  have key : ∀ k : ℕ, logHeight₁ (k : L) ≤ finrank ℚ L * Real.log k := by
    intro k
    have h := logHeight₁_sum_le (K := L) (Finset.range k) (fun _ => (1 : L))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
      smul_zero, add_zero] at h
    rwa [totalWeight_eq_finrank L] at h
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using key k
  · simpa using key k

public lemma w240756 {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι]
    (ω : ι → L) (Φ : MvPolynomial ι ℤ) (D : ℕ) (c : ℝ) (hD : Φ.totalDegree ≤ D)
    (hc : ∀ m, |(Φ.coeff m : ℝ)| ≤ c) (hc1 : 1 ≤ c) :
    logHeight₁ (aeval ω Φ) ≤ ((D + 1 : ℝ) ^ Fintype.card ι) *
      (finrank ℚ L * (Fintype.card ι * Real.log (D + 1) + Real.log c) +
        D * ∑ f, logHeight₁ (ω f)) := by
  classical
  set T := ∑ f, logHeight₁ (ω f) with w954161
  have hT : 0 ≤ T := Finset.sum_nonneg fun f _ => zero_le_logHeight₁ _
  have w846386 : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hn : (0 : ℝ) ≤ finrank ℚ L := by positivity
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have w727569 : 0 ≤ Real.log (D + 1) := Real.log_nonneg (by linarith)
  have w462571 : (1 : ℝ) ≤ (D + 1 : ℝ) ^ Fintype.card ι := one_le_pow₀ (by linarith)
  have hmf : ∀ m ∈ Φ.support, ∀ f, m f ≤ D := fun m hm f =>
    (monomial_le_degreeOf f hm).trans ((degreeOf_le_totalDegree Φ f).trans hD)
  have hcard : (Φ.support.card : ℝ) ≤ (D + 1 : ℝ) ^ Fintype.card ι := by
    have : Φ.support.card ≤ (D + 1) ^ Fintype.card ι := by
      calc Φ.support.card ≤ (Finset.univ : Finset (ι → Fin (D + 1))).card := by
            refine Finset.card_le_card_of_injOn (fun m f => ⟨min (m f) D, by omega⟩)
              (fun _ _ => Finset.mem_univ _) ?_
            intro m hm m' hm' h
            ext f
            have h1 := hmf m hm f
            have h2 := hmf m' hm' f
            have h3 := congrArg Fin.val (congrFun h f)
            simp only at h3
            omega
        _ = (D + 1) ^ Fintype.card ι := by simp
    exact_mod_cast this
  have w265045 : Real.log Φ.support.card ≤ Fintype.card ι * Real.log (D + 1) := by
    rcases Nat.eq_zero_or_pos Φ.support.card with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; positivity
    · rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast h0) hcard
  have w220495 : ∀ m ∈ Φ.support, logHeight₁ (algebraMap ℤ L (Φ.coeff m) * ∏ f, ω f ^ m f) ≤
      finrank ℚ L * Real.log c + D * T := by
    intro m hm
    refine (logHeight₁_mul_le _ _).trans (add_le_add ?_ ?_)
    · rw [eq_intCast]
      refine (w160270 _).trans (mul_le_mul_of_nonneg_left ?_ hn)
      have : 0 < |(Φ.coeff m : ℝ)| := by
        simpa [abs_pos] using (MvPolynomial.mem_support_iff.mp hm)
      exact Real.log_le_log this (hc m)
    · refine (logHeight₁_prod_le _ _).trans ?_
      rw [w954161, Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ => ?_
      rw [logHeight₁_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmf m hm f) (zero_le_logHeight₁ _)
  rw [aeval_def, eval₂_eq']
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank L]
  have hsum := Finset.sum_le_card_nsmul _ _ _ w220495
  rw [nsmul_eq_mul] at hsum
  have h1 : (finrank ℚ L : ℝ) * Real.log Φ.support.card ≤
      finrank ℚ L * (Fintype.card ι * Real.log (D + 1)) := mul_le_mul_of_nonneg_left w265045 hn
  have h2 : (Φ.support.card : ℝ) * (finrank ℚ L * Real.log c + D * T) ≤
      (D + 1 : ℝ) ^ Fintype.card ι * (finrank ℚ L * Real.log c + D * T) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have h3 : (finrank ℚ L : ℝ) * (Fintype.card ι * Real.log (D + 1)) ≤
      (D + 1 : ℝ) ^ Fintype.card ι * (finrank ℚ L * (Fintype.card ι * Real.log (D + 1))) :=
    le_mul_of_one_le_left (by positivity) w462571
  nlinarith

private lemma w523257 {ι : Type} [DecidableEq ι] (M : ℕ) (hM : 1 ≤ M)
    (T : Finset ι) :
    (∀ m, |(((∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m : ℤ) : ℝ)| ≤ 1) ∧
      ∀ m j, j ∉ T → m j ≠ 0 → (∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun m => ?_, fun m j _ hm => ?_⟩
    · simp only [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    · simp only [Finset.prod_empty, coeff_one]
      rw [ite_eq_right_iff]
      rintro rfl
      exact absurd rfl hm
  | insert a T w404379 ih =>
    obtain ⟨hb, hs⟩ := ih
    rw [Finset.prod_insert w404379]
    set p := ∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)
    have key : ∀ m, ((1 - X a ^ M) * p).coeff m =
        p.coeff m - if Finsupp.single a M ≤ m then p.coeff (m - Finsupp.single a M) else 0 := by
      intro m
      rw [sub_mul, one_mul, coeff_sub, mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
      simp
    refine ⟨fun m => ?_, fun m j hj hm => ?_⟩
    · rw [key]
      split_ifs with h
      · have w960052 : m a ≠ 0 := by
          have := h a
          simp only [Finsupp.single_eq_same] at this
          omega
        rw [hs m a w404379 w960052, zero_sub]
        push_cast
        rw [abs_neg]
        exact hb _
      · simpa using hb m
    · rw [key]
      have w110581 : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      have w415066 : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
      rw [hs m j w415066 hm]
      split_ifs with h
      · rw [hs _ j w415066]
        · simp
        · simpa [Finsupp.single_apply, Ne.symm w110581] using hm
      · simp

public lemma w075888 (d g : ℕ) (ι : Type) [Fintype ι] :
    ∃ D : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
      ∀ (ω : ι → 𝓞 L) (q : ℕ), q.Prime → q ≤ d →
      (∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal → ∃ f, ω f ∉ w.asIdeal) →
      ∃ Φ : ι → MvPolynomial ι ℤ, (∀ f, (Φ f).totalDegree ≤ D) ∧
        (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ 1) ∧
        ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
          ∑ f, aeval ω (Φ f) * ω f ^ g ∉ w.asIdeal := by
  classical
  set M := (g + 1) * (d ^ d).factorial with hM
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have w998494 : g ≤ M := le_trans (Nat.le_succ g) (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  set σ := Fintype.equivFin ι
  refine ⟨(Fintype.card ι + 1) * M, ?_⟩
  intro L _ _ hL ω q hq w146431 hω
  let Φ : ι → MvPolynomial ι ℤ := fun f =>
    X f ^ (M - g) * ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - X j ^ M)
  refine ⟨Φ, fun f => ?_, fun f m => ?_, fun w hw => ?_⟩
  ·
    have h1 : ∀ j, (1 - X j ^ M : MvPolynomial ι ℤ).totalDegree ≤ M := fun j =>
      (totalDegree_sub _ _).trans (by simp)
    calc (Φ f).totalDegree
        ≤ (X f ^ (M - g) : MvPolynomial ι ℤ).totalDegree +
            (∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - X j ^ M :
              MvPolynomial ι ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ M + Fintype.card ι * M := by
          gcongr
          · rw [totalDegree_X_pow]
            omega
          · refine (totalDegree_finsetProd _ _).trans ?_
            refine (Finset.sum_le_card_nsmul _ _ M fun j _ => h1 j).trans ?_
            rw [smul_eq_mul]
            gcongr
            exact Finset.card_filter_le _ _
      _ = (Fintype.card ι + 1) * M := by ring
  ·
    obtain ⟨hb, -⟩ := w523257 M hM1 (Finset.univ.filter (fun j => σ j < σ f))
    change |(((X f ^ (M - g) * ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f),
      (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m : ℤ) : ℝ)| ≤ 1
    rw [mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
    split_ifs
    · simpa using hb _
    · simp
  ·
    intro hmem
    set F := 𝓞 L ⧸ w.asIdeal
    let _ : Field F := Ideal.Quotient.field w.asIdeal
    let _ : Fintype F := Fintype.ofFinite F
    set π := Ideal.Quotient.mk w.asIdeal
    have hcard : Fintype.card F ≤ d ^ d := by
      have hdvd : ((Ideal.absNorm w.asIdeal : ℕ) : ℤ) ∣ Algebra.norm ℤ (q : 𝓞 L) :=
        Ideal.absNorm_dvd_norm_of_mem hw
      rw [show (q : 𝓞 L) = algebraMap ℤ (𝓞 L) (q : ℤ) by simp, Algebra.norm_algebraMap,
        RingOfIntegers.rank] at hdvd
      have w956047 : Ideal.absNorm w.asIdeal ∣ q ^ finrank ℚ L := by exact_mod_cast hdvd
      have hpos : 0 < q ^ finrank ℚ L := pow_pos hq.pos _
      have habs : Ideal.absNorm w.asIdeal = Fintype.card F := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      rw [← habs]
      calc Ideal.absNorm w.asIdeal ≤ q ^ finrank ℚ L := Nat.le_of_dvd hpos w956047
        _ ≤ q ^ d := Nat.pow_le_pow_right hq.pos hL
        _ ≤ d ^ d := Nat.pow_le_pow_left w146431 d
    have w461576 : ∀ a : F, a ≠ 0 → a ^ M = 1 := by
      intro a ha
      have h1 : a ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
      have h2 : 1 < Fintype.card F := Fintype.one_lt_card
      have w672845 : Fintype.card F - 1 ∣ M :=
        (Nat.dvd_factorial (by omega) (by omega)).trans (Dvd.intro_left _ rfl)
      obtain ⟨k, hk⟩ := w672845
      rw [hk, pow_mul, h1, one_pow]
    obtain ⟨f₀, hf₀, w159613⟩ := (Finset.univ.filter (fun f => ω f ∉ w.asIdeal)).exists_min_image σ
      (by obtain ⟨f, hf⟩ := hω w hw; exact ⟨f, by simp [hf]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₀ w159613
    have hbelow : ∀ j, σ j < σ f₀ → π (ω j) = 0 := by
      intro j hj
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_contra w462557
      exact absurd (w159613 j w462557) (not_le.mpr hj)
    have w300848 : π (ω f₀) ^ M = 1 := w461576 _ (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
    have hsum : π (∑ f, aeval ω (Φ f) * ω f ^ g) = 1 := by
      have w220495 : ∀ f, π (aeval ω (Φ f) * ω f ^ g) = π (ω f) ^ M *
          ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - π (ω j) ^ M) := by
        intro f
        simp only [Φ, map_mul, map_pow, map_prod, map_sub, map_one, aeval_X]
        rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel w998494]
      rw [map_sum, Finset.sum_eq_single f₀]
      · rw [w220495, w300848, one_mul]
        refine Finset.prod_eq_one fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hbelow j hj, zero_pow (by omega), sub_zero]
      · intro f _ hf
        rw [w220495]
        rcases lt_or_gt_of_ne (σ.injective.ne hf) with h | h
        · rw [hbelow f h, zero_pow (by omega), zero_mul]
        · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := f₀) (by simp [h]) ?_)
          rw [w300848, sub_self]
      · simp
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem] at hsum
    exact zero_ne_one hsum

private lemma w350419 {R : Type*} [CommRing R] (P : Ideal R) (hP : P ≠ ⊤)
    {q : ℕ} (hq : q.Prime) (w681560 : (q : R) ∈ P) (m : ℤ) (hm1 : -(q : ℤ) < m) (w304552 : m < q)
    (hm : (m : R) ∈ P) : m = 0 := by
  by_contra h0
  have hlt : m.natAbs < q := by omega
  have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr h0
  have w392499 : ¬ q ∣ m.natAbs := fun h => absurd (Nat.le_of_dvd hpos h) (by omega)
  have hcop : IsCoprime m (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
    simpa using ((Nat.Prime.coprime_iff_not_dvd hq).mpr w392499).symm
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : ((a * m + b * q : ℤ) : R) ∈ P := by
    push_cast
    exact P.add_mem (P.mul_mem_left _ hm) (P.mul_mem_left _ w681560)
  rw [hab, Int.cast_one] at h1
  exact hP ((Ideal.eq_top_iff_one P).mpr h1)

open scoped Classical in
private lemma w305399 {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (P : Ideal R) [hPp : P.IsPrime] (ω : ι → R) (g d q : ℕ) (hq : q.Prime)
    (w877104 : d < q) (w681560 : (q : R) ∈ P) (f₀ : ι) (hf₀ : ω f₀ ∉ P) :
    (Finset.univ.filter fun l : ι → Fin (d + 1) => ∑ f, ((l f : ℕ) : R) * ω f ^ g ∈ P).card ≤
      (d + 1) ^ (Fintype.card ι - 1) := by
  classical
  have key : Set.InjOn (fun (l : ι → Fin (d + 1)) (f : {f // f ≠ f₀}) => l f)
      (Finset.univ.filter fun l : ι → Fin (d + 1) => ∑ f, ((l f : ℕ) : R) * ω f ^ g ∈ P) := by
    intro l hl l' hl' heq
    replace hl := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
    replace hl' := (Finset.mem_filter.mp (Finset.mem_coe.mp hl')).2
    have hoff : ∀ f, f ≠ f₀ → l f = l' f := fun f hf => congrFun heq ⟨f, hf⟩
    have hdiff : ((((l f₀ : ℕ) : ℤ) - ((l' f₀ : ℕ) : ℤ) : ℤ) : R) * ω f₀ ^ g ∈ P := by
      have hsub : ∑ f, ((l f : ℕ) : R) * ω f ^ g - ∑ f, ((l' f : ℕ) : R) * ω f ^ g =
          ((((l f₀ : ℕ) : ℤ) - ((l' f₀ : ℕ) : ℤ) : ℤ) : R) * ω f₀ ^ g := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single f₀]
        · push_cast
          ring
        · intro f _ hf
          rw [hoff f hf]
          ring
        · simp
      rw [← hsub]
      exact P.sub_mem hl hl'
    have hm : ((((l f₀ : ℕ) : ℤ) - ((l' f₀ : ℕ) : ℤ) : ℤ) : R) ∈ P := by
      rcases hPp.mem_or_mem hdiff with h | h
      · exact h
      · exact absurd (hPp.mem_of_pow_mem g h) hf₀
    have w308160 := (l f₀).isLt
    have w911238 := (l' f₀).isLt
    have h0 := w350419 P hPp.ne_top hq w681560 _ (by omega) (by omega) hm
    funext f
    by_cases hf : f = f₀
    · rw [hf]
      apply Fin.ext
      omega
    · exact hoff f hf
  calc _ ≤ (Finset.univ : Finset ({f // f ≠ f₀} → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) key
    _ = (d + 1) ^ (Fintype.card ι - 1) := by
        simp [Fintype.card_subtype_compl, Fintype.card_fin]

private lemma w052471 (L : Type) [Field L] [NumberField L] (q : ℕ)
    (hq : q.Prime) : ∃ T : Finset (Ideal (𝓞 L)), T.card ≤ finrank ℚ L ∧
      ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal → w.asIdeal ∈ T := by
  classical
  set p : Ideal ℤ := Ideal.span {(q : ℤ)} with hp
  have hirr : Irreducible (q : ℤ) := (Nat.prime_iff_prime_int.mp hq).irreducible
  have w271331 : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  have hfin := IsDedekindDomain.primesOver_finite p (𝓞 L)
  let _ : Fintype (p.primesOver (𝓞 L)) := hfin.fintype
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)
    rw [Set.Finite.card_toFinset hfin]
    calc Fintype.card (p.primesOver (𝓞 L)) = ∑ _Q : p.primesOver (𝓞 L), 1 := by simp
      _ ≤ ∑ Q : p.primesOver (𝓞 L), Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := by
          apply Finset.sum_le_sum
          intro Q _
          have : Q.1.IsPrime := Q.2.1
          have h1 := Ideal.ramificationIdx_pos Q.1 ℤ
          have h2 := Ideal.inertiaDeg_pos Q.1 ℤ
          nlinarith
      _ = finrank ℤ (𝓞 L) := hsum
      _ = finrank ℚ L := RingOfIntegers.rank L
  · intro w hw
    rw [Set.Finite.mem_toFinset]
    refine ⟨w.isPrime, ⟨?_⟩⟩
    rw [Ideal.under_def]
    have hle : p ≤ Ideal.comap (algebraMap ℤ (𝓞 L)) w.asIdeal := by
      rw [hp, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      simpa using hw
    exact w271331.eq_of_le (Ideal.comap_ne_top _ w.isPrime.ne_top) hle

public lemma w155738 (d g : ℕ) (ι : Type) [Fintype ι] (L : Type) [Field L]
    [NumberField L] (hL : finrank ℚ L ≤ d) (ω : ι → 𝓞 L) (q : ℕ) (hq : q.Prime) (w877104 : d < q)
    (hω : ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal → ∃ f, ω f ∉ w.asIdeal) :
    ∃ l : ι → ℕ, (∀ f, l f ≤ d) ∧ ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
      ∑ f, (l f : 𝓞 L) * ω f ^ g ∉ w.asIdeal := by
  classical
  obtain ⟨T, hTcard, hT⟩ := w052471 L q hq
  set T' := T.filter fun P => P.IsPrime ∧ (q : 𝓞 L) ∈ P ∧ ∃ f, ω f ∉ P
  have w373821 : (Finset.univ.filter fun l : ι → Fin (d + 1) =>
      ∃ P ∈ T', ∑ f, ((l f : ℕ) : 𝓞 L) * ω f ^ g ∈ P).card < (d + 1) ^ Fintype.card ι := by
    rcases T'.eq_empty_or_nonempty with hE | ⟨P₀, hP₀⟩
    · simp [hE]
    have hι : 0 < Fintype.card ι := by
      obtain ⟨f, -⟩ := (Finset.mem_filter.mp hP₀).2.2.2
      exact Fintype.card_pos_iff.mpr ⟨f⟩
    calc _ ≤ ∑ P ∈ T', (Finset.univ.filter fun l : ι → Fin (d + 1) =>
          ∑ f, ((l f : ℕ) : 𝓞 L) * ω f ^ g ∈ P).card := by
          refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
          intro l hl
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hl ⊢
          exact hl
      _ ≤ ∑ _P ∈ T', (d + 1) ^ (Fintype.card ι - 1) := by
          apply Finset.sum_le_sum
          intro P hP
          obtain ⟨-, hPp, w681560, f₀, hf₀⟩ := Finset.mem_filter.mp hP
          exact w305399 P ω g d q hq w877104 w681560 f₀ hf₀
      _ = T'.card * (d + 1) ^ (Fintype.card ι - 1) := by simp
      _ ≤ d * (d + 1) ^ (Fintype.card ι - 1) := by
          gcongr
          exact (Finset.card_filter_le _ _).trans (hTcard.trans hL)
      _ < (d + 1) * (d + 1) ^ (Fintype.card ι - 1) := by
          have : 0 < (d + 1) ^ (Fintype.card ι - 1) := by positivity
          nlinarith
      _ = (d + 1) ^ Fintype.card ι := by
          rw [← pow_succ']
          congr 1
          omega
  obtain ⟨l, -, hl⟩ : ∃ l ∈ Finset.univ, l ∉ (Finset.univ.filter fun l : ι → Fin (d + 1) =>
      ∃ P ∈ T', ∑ f, ((l f : ℕ) : 𝓞 L) * ω f ^ g ∈ P) := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (ι → Fin (d + 1))) ⊆ _ := fun l hl => hcon l hl
    have := Finset.card_le_card this
    simp at this
    omega
  refine ⟨fun f => (l f : ℕ), fun f => Nat.lt_succ_iff.mp (l f).isLt, fun w hw hmem => hl ?_⟩
  obtain ⟨f, hf⟩ := hω w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.asIdeal,
    Finset.mem_filter.mpr ⟨hT w hw, w.isPrime, hw, f, hf⟩, hmem⟩

public lemma w717843 (S : Finset Nat.Primes) : ∃ e : Nat.Primes → ℤ,
    (∀ q ∈ S, ((q : ℕ) : ℤ) ∣ e q - 1) ∧ (∀ q ∈ S, ∀ p ∈ S, p ≠ q → ((p : ℕ) : ℤ) ∣ e q) ∧
    ∀ q ∈ S, 0 ≤ e q ∧ e q ≤ ∏ p ∈ S, ((p : ℕ) : ℤ) := by
  classical
  let N : Nat.Primes → ℕ := fun q => ∏ p ∈ S.erase q, (p : ℕ)
  refine ⟨fun q => ((N q * ((N q : ZMod (q : ℕ))⁻¹).val : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro q hq
    have : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    have hcop : Nat.Coprime (N q) q := by
      refine Nat.Coprime.prod_left fun p hp => ?_
      exact (Nat.coprime_primes p.2 q.2).mpr fun h => (Finset.ne_of_mem_erase hp) (Subtype.ext h)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one _ hcop, sub_self]
  · intro q hq p hp hpq
    have hdvd : (p : ℕ) ∣ N q := Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hpq, hp⟩)
    exact Int.natCast_dvd_natCast.mpr (hdvd.mul_right _)
  · intro q hq
    have : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    refine ⟨by positivity, ?_⟩
    have hlt : ((N q : ZMod (q : ℕ))⁻¹).val ≤ q := (ZMod.val_lt _).le
    have hP : N q * (q : ℕ) = ∏ p ∈ S, (p : ℕ) :=
      Finset.prod_erase_mul S (fun p : Nat.Primes => (p : ℕ)) hq
    have : N q * ((N q : ZMod (q : ℕ))⁻¹).val ≤ ∏ p ∈ S, (p : ℕ) :=
      hP ▸ Nat.mul_le_mul_left _ hlt
    change ((N q * ((N q : ZMod (q : ℕ))⁻¹).val : ℕ) : ℤ) ≤ ∏ p ∈ S, ((p : ℕ) : ℤ)
    exact_mod_cast this

public lemma w154426 (L : Type) [Field L] [NumberField L] (q : ℕ)
    (hq : q.Prime) : ∃ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal := by
  have w713276 : Ideal.span {(q : 𝓞 L)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    have h1 := hu.map (Algebra.norm ℤ (S := 𝓞 L))
    rw [show (q : 𝓞 L) = algebraMap ℤ (𝓞 L) (q : ℤ) by simp, Algebra.norm_algebraMap] at h1
    have hr : finrank ℤ (𝓞 L) ≠ 0 := Module.finrank_pos.ne'
    rw [isUnit_pow_iff hr, Int.isUnit_iff] at h1
    have := hq.two_le
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ w713276
  have w780477 : (q : 𝓞 L) ∈ M := hle (Ideal.mem_span_singleton_self _)
  refine ⟨⟨M, hM.isPrime, ?_⟩, w780477⟩
  rintro rfl
  rw [Ideal.mem_bot, Nat.cast_eq_zero] at w780477
  exact hq.ne_zero w780477

end w439130.w611278
