import P.M36312
import P.M37283

noncomputable section
namespace w439130.w906888
open NumberField Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ}

private def w444150 (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1

private def w802109 (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (w444150 J) 1

private def w718901 : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ w802109

private theorem w059879 (J : Finset (Fin r)) (i : Fin r) :
    w444150 J i = if i ∈ J then 1 else 0 := by
  simp [w444150, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem w363484 : Function.Injective (w444150 (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [w059879] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all

private theorem w586348 (J : Finset (Fin r)) : (w444150 J).degree = J.card := by
  simp [w444150, map_sum, Finsupp.degree_single]

private theorem w944627 (i : Fin r) : w802109 {i} = X i := by
  simp [w802109, w444150, X]

private theorem w698760 (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (w802109 J) = ∏ i ∈ J, s i := by
  rw [w802109, w444150, monomial_sum_one, map_prod]
  simp [aeval_monomial]

private theorem w970329 (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (w718901 c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [w718901, Fintype.linearCombination_apply, map_sum, w698760]

private theorem w164313 (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    v080867 s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [v080867, w733528, zsmul_eq_mul]

private theorem w871552 (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (w718901 c).coeff (w444150 J) = c J := by
  rw [w718901, Fintype.linearCombination_apply, coeff_sum]
  simp only [w802109, coeff_smul, coeff_monomial, smul_eq_mul, w363484.eq_iff,
    mul_ite, mul_one, mul_zero]
  simp

private theorem w166758 (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, w444150 J ≠ μ) : (w718901 c).coeff μ = 0 := by
  rw [w718901, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [w802109, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]

private theorem w634459 {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : w548576 ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((w718901 c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, w444150 J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [w871552, w586348]
    exact hc J
  · push Not at h
    simp [w166758 c μ h, hB]

private def v371670 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  w802109 p.1 * w802109 p.2 - w718901 (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))

private theorem w558854 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) :
    n • v371670 s σ p ∈ Ideal.span (Set.range (v371670 s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))

private theorem v340559 [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (w718901 (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) :
    v371670 s σ p ∈ v064536 s := by
  rw [v064536, RingHom.mem_ker]
  simp [v371670, hσ, w698760]

private theorem w308737 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ c, P - w718901 c ∈ Ideal.span (Set.range (v371670 s σ)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : w718901 (r := r) (Pi.single ∅ a) = C a := by
      simp [w718901, Fintype.linearCombination_apply_single, w802109, w444150,
        smul_eq_C_mul]
    rw [this, sub_self]
    exact zero_mem _
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨c', hc'⟩ := hQ
    refine ⟨c + c', ?_⟩
    rw [map_add]
    convert add_mem hc hc' using 1
    ring
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k)), ?_⟩
    have key : w718901 c * X i -
        w718901 (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • v371670 s σ (J, {i}) := by
      simp only [v371670, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← w944627, w718901, Fintype.linearCombination_apply, Finset.sum_mul,
        smul_mul_assoc]
    have : P * X i - w718901 (σ (∑ J, c J • ((∏ k ∈ J, s k) *
        ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - w718901 c) * X i + ∑ J, c J • v371670 s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => w558854 s σ _ _)

private theorem w046459 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (w718901 c) = 0) :
    w718901 c ∈ Ideal.span (Set.range (v371670 s σ)) := by
  have key : w718901 c = ∑ J, c J • v371670 s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← w970329, hc, map_zero]
    have h1 : ∑ J, c J • w718901 (σ (∏ i ∈ J, s i)) =
        w718901 (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : w802109 (r := r) ∅ = 1 := by simp [w802109, w444150]
    simp only [v371670, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, w718901, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => w558854 s σ _ _

private theorem w014480 [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (w718901 (σ x)) = x) :
    Ideal.span (Set.range (v371670 s σ)) = v064536 s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact v340559 s σ hσ p
  · obtain ⟨c, hc⟩ := w308737 s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (v371670 s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact v340559 s σ hσ p) hQ
      rwa [v064536, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [v064536, RingHom.mem_ker] at hP
    have w171211 : aeval s (w718901 c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (w046459 s σ c w171211)
    rwa [sub_add_cancel] at this

private theorem w414579 {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : w548576 ℓ c B) :
    w465618 ℓ 2 (w802109 J * w802109 J' - w718901 c) (Real.exp (2 * ℓ * r) + B) := by
  have w728137 : w802109 J * w802109 J' = monomial (w444150 J + w444150 J') 1 := by
    simp [w802109]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, w728137, coeff_monomial] at hμ
    by_cases h : w444150 J + w444150 J' = μ
    · subst h
      simp only [Finsupp.add_apply, w059879]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, w444150 K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [w059879]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (w166758 c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (w444150 J + w444150 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| *
        Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, w586348, w586348]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, w728137, Int.cast_sub]
    calc _ ≤ (|(((monomial (w444150 J + w444150 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((w718901 c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (w634459 hc hB μ)

private theorem w443431 {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, w548576 ℓ (L i) B) (hA : 0 ≤ A) :
    w548576 ℓ (∑ i, a i • L i) (d * (A * B)) := by
  intro J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc _ ≤ (∑ i, |(a i : ℝ)| * |(L i J : ℝ)|) * Real.exp (ℓ * J.card) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |(a i : ℝ)| * (|(L i J : ℝ)| * Real.exp (ℓ * J.card)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin d, A * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hL i J) (by positivity) hA
    _ = _ := by simp

private theorem v679815 [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ)
    (J : Finset (Fin r)) : house (((∏ i ∈ J, s i : 𝓞 F)) : F) ≤ Real.exp (ℓ * J.card) := by
  induction J using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc _ ≤ house ((s a : 𝓞 F) : F) * house (((∏ i ∈ J, s i : 𝓞 F)) : F) := by
          push_cast
          exact house_mul_le _ _
      _ ≤ Real.exp ℓ * Real.exp (ℓ * J.card) :=
          mul_le_mul (hs a) ih (house_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem w530929 [NumberField F] : 0 ≤ w836812 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem w785592 {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (w966046 : 0 ≤ X) (hX : X ≤ E ^ 2) :
    H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have w469865 : d ≤ d ^ 2 := by nlinarith
  have w043364 : R ≤ R ^ 2 := by nlinarith
  have w317364 : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have w952345 : 6 ≤ E := by nlinarith
  have h1 : d * S ≤ E / 6 := by
    have : d * S ≤ d ^ 2 * R ^ 2 * S := by
      have : d ≤ d ^ 2 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * d ^ 2 * (S * R) ≤ 2 * E := by
    have : d ^ 2 * S * R ≤ d ^ 2 * R ^ 2 * S := by
      have : 0 ≤ d ^ 2 * S := by positivity
      nlinarith
    nlinarith
  have h3 : d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E / 6 * E ^ 2 * (2 * E + E ^ 2) := by
    rw [← mul_assoc]
    gcongr
  have w400209 : 1 ≤ E := by linarith
  have w429335 : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ w400209 (by norm_num)
  have w238474 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ w400209 (by norm_num)
  have w849395 : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith

theorem w954551 : w552213 := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := w749658 F
  choose L w980278 w635146 using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (w718901 (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (w718901 (L i)) = ω i := fun i => by
      rw [w970329, ← w164313, w980278]
    calc aeval s (w718901 (σ x)) = ((aeval s).toLinearMap ∘ₗ w718901)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ w718901) ∘ L) (ω.repr x) :=
          Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨v371670 s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact w014480 s σ hσ
  obtain ⟨hℓ, w302672, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := w423536 F
  set R := Real.exp (w836812 F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp w530929
  have w238992 : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have w957510 : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (w740804 F) = 6 * d ^ 2 * R ^ 2 := by
      rw [w740804, Real.exp_add, Real.exp_log (by unfold w640820; positivity),
        w640820]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change w465618 ℓ 2 (v371670 s σ (e.symm j)) _
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have w439582 : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) *
          house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((v679815 s hP.w671160 J).trans (Real.exp_le_exp.2 (w439582 J)))
          ((v679815 s hP.w671160 J').trans (Real.exp_le_exp.2 (w439582 J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have w507174 : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : w548576 ℓ (σ x) (d *
      ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [w507174]
    refine w443431 _ _ (fun i => hω.w721637 x i) (fun i K => (w635146 i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [w238992]
    gcongr
    exact hω.w671160 i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have w724196 := w414579 hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change w465618 ℓ 2 (w802109 J * w802109 J' - w718901 (σ x)) _
  refine ⟨w724196.1, fun μ => (w724196.2 μ).trans ?_⟩
  rw [w957510]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← w238992, Real.exp_le_exp]
    linarith
  have := w785592 hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this

theorem w696762 : w552213 := w954551

end w439130.w906888
