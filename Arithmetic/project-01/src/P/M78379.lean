module
public import P.M00268
public import P.M06849

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module w121505 IsDedekindDomain

private lemma w942177 (r : ℚ) : Real.log r.den ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by exact_mod_cast r.den_pos)
  exact_mod_cast le_max_right _ _

private lemma w433660 (r : ℚ) :
    Real.log (max 1 |(r : ℝ)|) ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by positivity)
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have habs : |(r : ℝ)| ≤ |(r.num : ℝ)| := by
    rw [Rat.cast_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r.den)]
    exact div_le_self (abs_nonneg _) hd
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact max_le (le_max_of_le_right hd) (le_max_of_le_left habs)

private lemma w440555 {ι : Type} [Fintype ι] (r : ι → ℚ) (S : Finset ℕ) (c₀ : ℕ)
    (hS : ∀ q ∈ S, q.Prime)
    (w573381 : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀) (B : ℝ)
    (hB : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B) :
    ∃ n : ℕ, 0 < n ∧ (∀ q ∈ S, padicValNat q n ≤ padicValNat q c₀) ∧
      Real.log n ≤ Fintype.card ι * B ∧
      ∀ i, ∃ N : ℤ, (N : ℚ) / n = r i ∧ w439130.v023688 N ≤ (Fintype.card ι + 1) * B := by
  classical
  set n := Finset.univ.lcm (fun i => (r i).den) with hn
  have w939041 : ∀ s : Finset ι, s.lcm (fun i => (r i).den) ≠ 0 := fun s => by
    rw [Ne, Finset.lcm_eq_zero_iff]; simp [Rat.den_ne_zero]
  have w143865 : 0 < n := Nat.pos_of_ne_zero (w939041 _)
  have hdvd : ∀ i, (r i).den ∣ n := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have w463900 : Real.log n ≤ Fintype.card ι * B := by
    have hle : n ≤ ∏ i, (r i).den :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ => (r i).den_pos) (Finset.lcm_dvd_prod _ _)
    calc Real.log n ≤ Real.log ((∏ i, (r i).den : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast w143865) (by exact_mod_cast hle)
      _ = ∑ i, Real.log (r i).den := by
          push_cast; rw [Real.log_prod]; intro i _; have := (r i).den_pos; positivity
      _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => (w942177 _).trans (hB i)
      _ = _ := by simp
  refine ⟨n, w143865, ?_, w463900, ?_⟩
  · intro q hq
    have hp := hS q hq
    have key : ∀ s : Finset ι,
        (s.lcm fun i => (r i).den).factorization q ≤ padicValNat q c₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.lcm_insert]
        change (Nat.lcm (r a).den (s.lcm fun i => (r i).den)).factorization q ≤ _
        rw [Nat.factorization_lcm (r a).den_ne_zero (w939041 s), Finsupp.sup_apply]
        exact max_le (by rw [Nat.factorization_def _ hp]; exact w573381 q hq a) ih
    rw [← Nat.factorization_def _ hp]; exact key _
  · intro i
    obtain ⟨k, hk⟩ := hdvd i
    have hden : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
    have w271105 : (((k : ℤ) * (r i).num : ℤ) : ℝ) = n * (r i : ℝ) := by
      rw [hk, Rat.cast_def]; push_cast; field_simp
    refine ⟨k * (r i).num, ?_, ?_⟩
    · have : ((((k : ℤ) * (r i).num : ℤ) : ℚ) / n : ℚ) = r i := by
        have w594804 : ((r i).den : ℚ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
        have w532320 : (k : ℚ) ≠ 0 := by
          rintro h; simp only [Nat.cast_eq_zero] at h; subst h; simp at hk; omega
        rw [hk]; push_cast
        rw [mul_comm ((r i).den : ℚ), mul_div_mul_left _ _ w532320, Rat.num_div_den]
      exact this
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast w143865
      have hmax : max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)| ≤ n * max 1 |(r i : ℝ)| := by
        rw [w271105, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)]
        exact max_le (by nlinarith [le_max_left (1 : ℝ) |(r i : ℝ)|])
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      unfold w439130.v023688
      calc Real.log (max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)|)
          ≤ Real.log (n * max 1 |(r i : ℝ)|) := Real.log_le_log (by positivity) hmax
        _ = Real.log n + Real.log (max 1 |(r i : ℝ)|) := by
            rw [Real.log_mul (by positivity) (by positivity)]
        _ ≤ Fintype.card ι * B + B := add_le_add w463900 ((w433660 _).trans (hB i))
        _ = _ := by ring

private lemma w876709 {q : ℕ} [hq : Fact q.Prime] {r : ℚ} {m : ℕ}
    (h : r ≠ 0 → -(m : ℤ) ≤ padicValRat q r) : padicValNat q r.den ≤ m := by
  by_cases hd : q ∣ r.den
  · have hr : r ≠ 0 := by
      rintro rfl; simp only [Rat.den_zero, Nat.dvd_one] at hd; exact hq.out.ne_one hd
    have hnum : ¬ q ∣ r.num.natAbs := fun hn =>
      hq.out.ne_one ((Nat.Coprime.coprime_dvd_left hn r.reduced).eq_one_of_dvd hd)
    have h1 := h hr
    have h0 : padicValInt q r.num = 0 :=
      padicValInt.eq_zero_of_not_dvd (by rwa [Int.natCast_dvd])
    simp only [padicValRat, h0] at h1
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hd]; exact Nat.zero_le _

section w687158

variable {K : Type} [Field K] [NumberField K]

private lemma w398225 {x : K} (hx : IsIntegral ℤ x)
    (w : HeightOneSpectrum (𝓞 K)) : w.valuation K x ≤ 1 := by
  have : x = algebraMap (𝓞 K) K (⟨x, hx⟩ : 𝓞 K) := rfl
  rw [this]; exact w.valuation_le_one _

private lemma w578776 {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K m = 1 := by
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hq).mpr hm)
  obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hab
  rw [show (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmw
  have : (1 : 𝓞 K) ∈ w.asIdeal :=
    hab ▸ add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ hmw)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)

private lemma w986138 {q : ℕ} (k : ℕ) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∉ w.asIdeal) : w.valuation K ((q : K) ^ k) = 1 := by
  rw [map_pow, show (q : K) = algebraMap (𝓞 K) K (q : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hw, one_pow]

private lemma w788474 {q : ℕ} (hq : q.Prime) {x : K}
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ 1) :
    ∃ m : ℕ, ¬ q ∣ m ∧ IsIntegral ℤ ((m : K) * x) := by
  have halg : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
  obtain ⟨k, m, hm, w895458⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hy0) q
    hq.ne_one
  refine ⟨m, hm, ?_⟩
  have hyv : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((y.natAbs : K) * x) ≤ 1 := by
    intro w
    have h := w398225 hy w
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with hy' | hy'
    · rw [hy'] at h; simpa using h
    · rw [hy'] at h; simpa using h
  have hint : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((m : K) * x) ≤ 1 := by
    intro w
    by_cases hw : (q : 𝓞 K) ∈ w.asIdeal
    · rw [map_mul, w578776 hq hm w hw, one_mul]; exact hx w hw
    · have h2 := hyv w
      rw [w895458] at h2; push_cast at h2
      rwa [mul_assoc, map_mul, w986138 k w hw, one_mul] at h2
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K _ hint
  rw [← hz]; exact z.isIntegral_coe

private lemma w486271 {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m) {x : K}
    (hx : IsIntegral ℤ ((m : K) * x)) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K x ≤ 1 := by
  have h := w398225 hx w
  rwa [map_mul, w578776 hq hm w hw, one_mul] at h

end w687158

private lemma w803972 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {q : ℕ} (hq : q.Prime) {x : L}
    (hx : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' x) ≤ 1)
    (v : HeightOneSpectrum (𝓞 L)) (w573381 : (q : 𝓞 L) ∈ v.asIdeal) : v.valuation L x ≤ 1 := by
  obtain ⟨m, hm, hint⟩ := w788474 hq hx
  have : IsIntegral ℤ ((m : L) * x) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ L L') (algebraMap L L').injective]
    simpa using hint
  exact w486271 hq hm this v w573381

private lemma w958919 {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : (minpoly ℚ θ).natDegree = finrank ℚ K := by
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ), hθ,
    IntermediateField.finrank_top']

private lemma w175691 {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ K) → ℚ}
    (h : ∑ k, (c k : K) * θ ^ (k : ℕ) = ∑ k, (c' k : K) * θ ^ (k : ℕ)) : c = c' := by
  have hli := (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast (w958919 hθ).symm)
    (Fin.cast_injective _)
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [Function.comp_apply, Fin.val_cast, sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    exact sub_eq_zero.mpr h)
  funext k; exact sub_eq_zero.mp (this k)

private lemma w190814 {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (k : ℕ) :
    ((minpoly ℚ (θ : K)).coeff k).den = 1 := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe, Polynomial.coeff_map]
  simp

private lemma w153538 {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {n : ℤ} {N : Fin (finrank ℚ K) → ℤ}
    (hN : ∀ k, (N k : ℚ) / n = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = w091359 (finrank ℚ K) n N := by
  conv_lhs => rw [(minpoly.monic (Algebra.IsIntegral.isIntegral θ)).as_sum]
  rw [w958919 hθ, w091359, ← Fin.sum_univ_eq_sum_range
    (fun k => Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ k)]
  simp only [hN]

private lemma w588106 {K : Type} [Field K] [CharZero K] {m : ℕ} {θ : K} {n : ℤ}
    {N : Fin m → ℤ} {c : Fin m → ℚ} {α : K} (hα : α = ∑ k, (c k : K) * θ ^ (k : ℕ))
    (hN : ∀ k, (N k : ℚ) / n = c k) : w457685 θ n N α := by
  rw [w457685, hα]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hN k]; push_cast; rfl

private lemma w034843 {K : Type} [Field K] [NumberField K] {σ : Type}
    (w : HeightOneSpectrum (𝓞 K)) (P : MvPolynomial σ ℤ) (x : σ → K)
    (hx : ∀ i, w.valuation K (x i) ≤ 1) : w.valuation K (aeval x P) ≤ 1 := by
  have : aeval x P ∈ (w.valuation K).integer := by
    rw [aeval_def]
    exact eval₂_mem (fun i _ => by rw [eq_intCast]; exact intCast_mem _ _)
      (fun i => (Valuation.mem_integer_iff _ _).mpr (hx i))
  exact this

private lemma w043391 {K : Type} [Field K] [NumberField K] {S : Finset ℕ} {c₀ : ℕ}
    (hS : ∀ q ∈ S, q.Prime) {θ : 𝓞 K} (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤)
    (hidx : ∀ q ∈ S, padicValNat q (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
      padicValNat q c₀)
    (hbc : ∀ (q : Nat.Primes) (α : K), (∀ w : HeightOneSpectrum (𝓞 K),
      ((q : ℕ) : 𝓞 K) ∈ w.asIdeal → w.valuation K α ≤ 1) →
      ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
        ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
          (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤ padicValRat (q : ℕ) (c k))
    {C₁ : ℝ} (hch : ∀ α : K, ∃ c : Fin (finrank ℚ K) → ℚ,
      α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧ ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1))
    (α : K) (hα : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal →
      w.valuation K α ≤ 1) :
    ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
      (∀ k, ∀ q ∈ S, padicValNat q (c k).den ≤ padicValNat q c₀) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1) := by
  obtain ⟨c, hc, w702812⟩ := hch α
  refine ⟨c, hc, fun k q hq => ?_, w702812⟩
  obtain ⟨c', hc', w144612⟩ := hbc ⟨q, hS q hq⟩ α (hα q hq)
  have hcc : c = c' := w175691 hθ (hc.symm.trans hc')
  have : Fact q.Prime := ⟨hS q hq⟩
  exact (w876709 (by rw [hcc]; exact w144612 k)).trans (hidx q hq)

private lemma w234649 {h C X : ℝ} {f d : ℕ} (hf : 0 < f) (hfd : f ≤ d)
    (hX : 0 ≤ X) (H : h / f ≤ C * X) : h ≤ d * (max C 0 * X) := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have h1 : h ≤ (max C 0 * X) * f := by
    rw [div_le_iff₀ hf'] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hf'.le)
  have h2 : (max C 0 * X) * f ≤ (max C 0 * X) * d :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hfd) (mul_nonneg (le_max_right _ _) hX)
  linarith

private lemma w448658 {C Y Y' : ℝ} (hY : 0 ≤ Y) (w294601 : Y ≤ Y') :
    C * Y ≤ max C 0 * Y' :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) hY).trans
    (mul_le_mul_of_nonneg_left w294601 (le_max_right _ _))

private lemma w662756 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L), x] ≤ logHeight ![(1 : L'), algebraMap L L' x] := by
  have w795580 : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have w288655 : 0 < finrank ℚ L' := Module.finrank_pos
  have hrel : 1 ≤ finrank L L' :=
    Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at w795580; omega
  have w573381 : ![(1 : L'), algebraMap L L' x] = algebraMap L L' ∘ ![(1 : L), x] := by
    funext i; fin_cases i <;> simp
  rw [w573381, w439130.w056416.w469177]
  exact le_mul_of_one_le_left (logHeight_nonneg _) (by exact_mod_cast hrel)

private lemma w320735 {F : ℕ → ℕ} (hF : Computable F) :
    Computable fun N : ℕ => ((4 + 3 * N) * (N + 1) + 1) * (F N * (2 * N * N + 1)) := by
  have hM : Primrec fun N : ℕ => (4 + 3 * N) * (N + 1) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) (Primrec.const 1)
  have hB : Primrec fun N : ℕ => 2 * N * N + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      Primrec.id) (Primrec.const 1)
  exact Primrec.nat_mul.to_comp.comp hM.to_comp (Primrec.nat_mul.to_comp.comp hF hB.to_comp)

theorem w271031 : w939677 := by
  rintro ⟨w920562, -, hBC⟩ ⟨FC, w807590, w618489⟩
  refine ⟨fun N _ => ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)),
    (w320735 w807590).comp Computable.fst, ?_⟩
  intro 𝒞 N g d K w512402 c₀ a₀ α hsize _ w490760 _ w170541 L L' _ _ _ _ _ t y w557457 S hS w926297 hvalid hprim
    w266023 w125360 w167635 hG hA
  obtain ⟨-, -, -, -, -, -, w467238, w101105, w287564, -⟩ := hsize
  have hC₁ := w618489 N d w490760
  have hC₂ := hBC N d 0 w490760 (Nat.zero_le _)
  generalize w361138 : ((FC N : ℕ) : ℝ) = C₁ at hC₁
  generalize w838573 : ((w512402 : ℕ) : ℝ) = C₀ at w266023 w125360 w167635 hG hA
  set M : ℕ := (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * (d + 1) with hM
  beta_reduce
  set w857780 : ℕ := ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)) with w653367
  have w795580 : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have w288655 : 0 < finrank ℚ L' := Module.finrank_pos
  have w445726 : 0 < finrank ℚ L := Module.finrank_pos
  have hrel : 0 < finrank L L' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at w795580; omega
  have w982747 : finrank ℚ L' ≤ d := w926297.1
  have w546845 : finrank ℚ L ≤ d := (w795580 ▸ Nat.le_mul_of_pos_right _ hrel).trans w982747
  set X := w256841 t + 1 with w836095
  have hX1 : 1 ≤ X := by
    have : 0 ≤ w256841 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    linarith
  have w966046 : 0 ≤ X := by linarith
  set C₀' := max C₀ 0 with w744809
  set C₁' := max C₁ 0 with w947119
  have w085040 : 0 ≤ C₀' := le_max_right _ _
  have w622780 : 0 ≤ C₁' := le_max_right _ _
  have hconst : ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) ≤ w857780 := by
    have hMN : M ≤ (4 + 3 * N) * (N + 1) := by
      rw [hM]; exact Nat.mul_le_mul (by omega) (by omega)
    have w758615 : C₁' = FC N := by rw [w947119, ← w361138]; exact max_eq_left (Nat.cast_nonneg _)
    have w344706 : C₀' ≤ N := by
      rw [w744809, ← w838573]; exact max_le (by exact_mod_cast w170541) (Nat.cast_nonneg _)
    have w841092 : (d : ℝ) ≤ N := by exact_mod_cast w490760
    have w495075 : (M : ℝ) ≤ (4 + 3 * N) * (N + 1) := by exact_mod_cast hMN
    rw [w758615, w653367]; push_cast
    gcongr
  set T : ℝ := d * (C₀' * X) with hT
  have w404670 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg w085040 w966046)
  obtain ⟨w259098, w349025, -, w736210, -⟩ := hvalid
  obtain ⟨⟨θ, w918553, w404654⟩, ⟨θ', w079776, w702590⟩, w641307⟩ := hprim
  rw [w079776] at w259098 w266023
  rw [w918553] at w349025 w125360
  have w793974 : logHeight ![(1 : L'), (θ' : L')] ≤ T := w234649 w288655 w982747 w966046 w266023
  have w547368 : logHeight ![(1 : L), (θ : L)] ≤ T := w234649 w445726 w546845 w966046 w125360
  have w832961 : ∀ v, logHeight ![(1 : L'), w557457.v779970 t y v] ≤ T :=
    fun v => w234649 w288655 w982747 w966046 (w167635 v)
  have hHG : logHeight ![(1 : L'), w557457.G] ≤ T := w234649 w288655 w982747 w966046 hG
  have w279836 : ∀ f, logHeight ![(1 : L'), w557457.A f] ≤ T :=
    fun f => w234649 w288655 w982747 w966046 (hA f)
  have w473348 : ∀ a, logHeight ![(1 : L), w557457.s * t a] ≤ T :=
    fun a => (w662756 (L' := L') _).trans (w832961 (Sum.inl a))
  have w529615 : logHeight ![(1 : L'), algebraMap L L' (θ : L)] ≤ T := by
    have w573381 : ![(1 : L'), algebraMap L L' (θ : L)] = algebraMap L L' ∘ ![(1 : L), (θ : L)] := by
      funext i; fin_cases i <;> simp
    rw [w573381, w439130.w056416.w469177]
    calc (finrank L L' : ℝ) * logHeight ![(1 : L), (θ : L)]
        = logHeight ![(1 : L), (θ : L)] * finrank ℚ L * finrank L L' / finrank ℚ L := by
          field_simp
      _ = logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' := by
          rw [← w795580]; push_cast; ring
      _ ≤ T := by
          have h1 := w125360
          have h2 : logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' ≤
              C₀ * X * finrank ℚ L' :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          have h3 : C₀ * X * finrank ℚ L' ≤ C₀' * X * d :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) w966046)
              (by exact_mod_cast w982747) (Nat.cast_nonneg _) (mul_nonneg w085040 w966046)
          rw [hT]; linarith
  have w394332 : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' w557457.G ≤ 1 := by
    intro q hq w hw
    obtain ⟨w800715, w539582, -, w203990⟩ := w641307 q hq
    obtain ⟨f₀, hf₀⟩ := (w203990 w hw).2
    have hW : w.valuation L' (aeval (w557457.v779970 t y) (𝒞.W f₀)) ≤ 1 :=
      w034843 w _ _ fun v => by
        rcases v with a | j
        · exact (w800715 w hw).1 a
        · exact w539582 j w hw
    have hmul : w557457.G * w557457.omega t y f₀ = aeval (w557457.v779970 t y) (𝒞.W f₀) := by
      rw [w950109.omega]; field_simp
    rw [← hmul, map_mul, hf₀, mul_one] at hW
    exact hW
  have w763629 : ∀ a, ∀ q ∈ S, ∀ v : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ v.asIdeal →
      v.valuation L (w557457.s * t a) ≤ 1 :=
    fun a q hq => w803972 (hS q hq) fun w hw => ((w641307 q hq).1 w hw).1 a
  have hbc := (hC₂ L w546845).2 θ w349025
  have hbc' := (hC₂ L' w982747).2 θ' w259098
  have hch := (hC₁ L w546845 (θ : L) w349025).2
  have w374706 := (hC₁ L' w982747 (θ' : L') w259098).2
  obtain ⟨w593578, w860387, w922685, w482988⟩ := w043391 hS w259098 w702590 hbc' w374706
    (algebraMap L L' (θ : L)) fun q hq w hw =>
      w398225 (θ.isIntegral_coe.algebraMap) w
  choose w809109 w916902 w776232 w029126 using fun a =>
    w043391 hS w349025 w404654 hbc hch (w557457.s * t a) (w763629 a)
  choose cH w702812 w893204 w265000 using fun j =>
    w043391 hS w259098 w702590 hbc' w374706 (w557457.v779970 t y (Sum.inr j))
      fun q hq => (w641307 q hq).2.1 j
  obtain ⟨cG, w344235, w525752, w248863⟩ := w043391 hS w259098 w702590 hbc' w374706 w557457.G w394332
  choose w929975 w970366 w068705 w249360 using fun f =>
    w043391 hS w259098 w702590 hbc' w374706 (w557457.A f) fun q hq => (w641307 q hq).2.2.1 f
  let r : w804793 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun k => (minpoly ℚ (θ : L)).coeff k)
      (Sum.elim (fun k => (minpoly ℚ (θ' : L')).coeff k) (Sum.elim w593578
        (Sum.elim (fun p => w809109 p.1 p.2) (Sum.elim (fun p => cH p.1 p.2)
          (Sum.elim cG (fun p => w929975 p.1 p.2)))))))
  set B : ℝ := C₁' * (2 * T + 1) with hB
  have hB0 : 0 ≤ B := mul_nonneg w622780 (by linarith)
  have hY : ∀ {h₁ h₂ : ℝ}, 0 ≤ h₁ → 0 ≤ h₂ → h₁ ≤ T → h₂ ≤ T → C₁ * (h₁ + h₂ + 1) ≤ B :=
    fun w519175 w706071 w043998 w539160 => w448658 (by linarith) (by linarith)
  have w573381 : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀ := by
    intro q hq i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp [r]
    · simp [r, w190814]
    · simp [r, w190814]
    · exact w922685 k q hq
    · exact w776232 a k q hq
    · exact w893204 j k q hq
    · exact w525752 k q hq
    · exact w068705 f k q hq
  have w816854 : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B := by
    intro i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp only [r, Sum.elim_inl]
      rw [← logHeight₁_eq_logHeight, logHeight₁_one]; exact hB0
    · exact ((hC₁ L w546845 (θ : L) w349025).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) w547368 w404670
        simpa using this)
    · exact ((hC₁ L' w982747 (θ' : L') w259098).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) w793974 w404670
        simpa using this)
    · exact (w482988 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) w793974 w529615)
    · exact (w029126 a k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) w547368 (w473348 a))
    · exact (w265000 j k).trans
        (hY (logHeight_nonneg _) (logHeight_nonneg _) w793974 (w832961 (Sum.inr j)))
    · exact (w248863 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) w793974 hHG)
    · exact (w249360 f k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) w793974 (w279836 f))
  obtain ⟨n, w143865, w867565, w998374, hN⟩ := w440555 r S c₀ hS w573381 B w816854
  choose N w271105 w247537 using hN
  have w815254 : N (Sum.inl ()) = n := by
    have h := w271105 (Sum.inl ())
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast w143865.ne'
    simp only [r, Sum.elim_inl, div_eq_one_iff_eq hn'] at h
    exact_mod_cast h
  let ζ : w121505 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ :=
    Sum.elim (fun p => bif p.1 then 0 else N p.2) 0
  have hden : ζ (den false) = n := w815254
  have w721131 : ∀ i, (ζ (Sum.inl (false, i)) : ℚ) / (ζ (den false) : ℚ) = r i := fun i => by
    rw [hden]; exact_mod_cast w271105 i
  have hcard : (Fintype.card (w804793 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
    have : Fintype.card (w804793 𝒞 (finrank ℚ L) (finrank ℚ L')) ≤ M := by
      simp only [w804793, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, hM]
      have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) w546845
      have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) w982747
      have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) w982747
      nlinarith
    exact_mod_cast this
  have w471838 : ((Fintype.card (w804793 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) + 1) * B ≤
      w857780 * X := by
    have w791868 : 2 * T + 1 ≤ (2 * d * C₀' + 1) * X := by
      rw [hT]; nlinarith
    have hBX : B ≤ C₁' * (2 * d * C₀' + 1) * X := by
      rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left w791868 w622780
    calc _ ≤ ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1) * X) :=
          mul_le_mul (by linarith) hBX hB0 (by positivity)
      _ = ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) * X := by ring
      _ ≤ w857780 * X := mul_le_mul_of_nonneg_right hconst w966046
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hden]; exact_mod_cast w143865
  · rw [w079776]; exact w153538 w259098 fun k => w721131 _
  · rw [w918553]; exact w153538 w349025 fun k => w721131 _
  · rw [w079776, w918553]; exact w588106 w860387 fun k => w721131 _
  · intro a; rw [w918553]; exact w588106 (w916902 a) fun k => w721131 _
  · intro j; rw [w079776]; exact w588106 (w702812 j) fun k => w721131 _
  · rw [w079776]; exact w588106 w344235 fun k => w721131 _
  · intro f; rw [w079776]; exact w588106 (w970366 f) fun k => w721131 _
  · intro q hq
    rw [hden]
    simpa [padicValInt] using w867565 q hq
  · rw [hden]; push_cast
    calc Real.log n ≤ _ * B := w998374
      _ ≤ (Fintype.card (w804793 𝒞 (finrank ℚ L) (finrank ℚ L')) + 1) * B :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB0
      _ ≤ _ := w471838
  · intro l hl
    rcases l with ⟨c', i⟩ | l
    · simp only [v232321] at hl
      subst hl
      exact (w247537 i).trans w471838
    · exact hl.elim

end w439130.w611278
