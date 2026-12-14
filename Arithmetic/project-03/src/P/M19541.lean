module

public import P.M04014

@[expose] public section

noncomputable section

namespace w439130.w611278

open Finset

section Core

variable {F E : Type} [Field F] [Field E] [Algebra F E] {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]

open IsDedekindDomain

private theorem w105414 {k L : Type*} [Field k] [Field L] [Algebra k L] (l : ℕ)
    (hl : l.Prime) (h : Module.finrank k L = l) :
    ∃ a : L, a ≠ 0 ∧ ∀ c : ℕ → k, ∑ i ∈ range l, algebraMap k L (c i) * a ^ i = 0 →
      ∀ i ∈ range l, c i = 0 := by
  have : FiniteDimensional k L := Module.finite_of_finrank_pos (h ▸ hl.pos)
  have hbt : (⊥ : IntermediateField k L) ≠ ⊤ := by
    intro hbt
    have h1 := IntermediateField.finrank_eq_one_iff.2 hbt.symm
    rw [IntermediateField.finrank_top', h] at h1
    exact hl.one_lt.ne' h1
  obtain ⟨a, -, ha⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hbt)
  have hint : IsIntegral k a := .of_finite k a
  have w795580 : (minpoly k a).natDegree = l := by
    rw [← IntermediateField.adjoin.finrank hint]
    have hdvd : Module.finrank k (IntermediateField.adjoin k {a}) ∣ l := by
      rw [← h, ← Module.finrank_mul_finrank k (IntermediateField.adjoin k {a}) L]
      exact dvd_mul_right _ _
    rcases hl.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · exact absurd (IntermediateField.adjoin_simple_eq_bot_iff.1
        (IntermediateField.finrank_eq_one_iff.1 h1)) ha
    · exact h1
  refine ⟨a, fun h0 => ha (h0 ▸ zero_mem _), fun c hc => ?_⟩
  set q : Polynomial k := ∑ i ∈ range l, Polynomial.C (c i) * Polynomial.X ^ i with hq
  have hqa : Polynomial.aeval a q = 0 := by
    rw [hq, map_sum, ← hc]
    simp [Polynomial.aeval_def, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have w190203 : q = 0 := by
    by_contra w190203
    have h1 := minpoly.degree_le_of_ne_zero k a w190203 hqa
    have h2 : q.degree < l := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi)
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), w795580] at h1
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  intro i hi
  have := congrArg (fun q => Polynomial.coeff q i) w190203
  simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd hi h)] at this
  simpa using this

private theorem w477752 (hU : w254701) [CharZero F]
    [FiniteDimensional F E] (l : ℕ) (hl : l.Prime) (hrank : Module.finrank F E = l)
    (A : ValuationSubring F) [IsDiscreteValuationRing A] [HenselianLocalRing A]
    (w : Valuation E Γ₀) (hA : ∀ x : F, w (algebraMap F E x) ≤ 1 ↔ x ∈ A) :
    ∃ α : E, α ≠ 0 ∧
      ((∀ i ∈ Ioo 0 l, ∀ c : F, w (α ^ i) ≠ w (algebraMap F E c)) ∨
        (w α = 1 ∧ ∀ a : ℕ → F, (∀ i ∈ range l, w (algebraMap F E (a i)) ≤ 1) →
          (∃ j ∈ range l, w (algebraMap F E (a j)) = 1) →
          w (∑ i ∈ range l, algebraMap F E (a i) * α ^ i) = 1)) := by
  classical
  let : Algebra A E := ((algebraMap F E).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.IsTorsionFree A E := Module.isTorsionFree_iff_algebraMap_injective.2
    ((algebraMap F E).injective.comp (IsFractionRing.injective A F))
  let C := integralClosure A E
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A F E C
  have : IsFractionRing C E := IsIntegralClosure.isFractionRing_of_finite_extension A F E C
  have : Module.Finite A C := IsIntegralClosure.finite A F E C
  have : Module.Free A C := IsIntegralClosure.module_free A F E C
  have w045884 : Module.finrank A C = l := (IsIntegralClosure.rank A F E C).trans hrank
  set p := IsLocalRing.maximalIdeal A with w218842
  have hp0 : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field A
  have hmem : ∀ Q : HeightOneSpectrum C, ∀ x : A, x ∈ p ↔ algebraMap A C x ∈ Q.asIdeal := by
    intro Q x
    have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A E
    have := Q.isPrime
    have hQ : Q.asIdeal.under A = p :=
      IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance
        (Ideal.IsIntegral.under_ne_bot A Q.ne_bot))
    rw [← hQ]
    exact Ideal.mem_comap
  have huniq : ∀ Q : HeightOneSpectrum C,
      (Q.valuation E).valuationSubring = w.valuationSubring := by
    intro Q
    have h1 : w.valuationSubring.comap (algebraMap F E) = A := by
      ext x
      rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, hA]
    have h2 : (Q.valuation E).valuationSubring.comap (algebraMap F E) = A := by
      ext x
      rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
      constructor
      · intro hx
        by_contra hxA
        have hinv : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hxA
        have hp : (⟨x⁻¹, hinv⟩ : A) ∈ p := by
          rw [w218842, ValuationSubring.valuation_lt_one_iff]
          change A.valuation x⁻¹ < 1
          rw [map_inv₀]
          exact inv_lt_one_of_one_lt₀ (lt_of_not_ge (mt (A.valuation_le_one_iff x).1 hxA))
        have hlt := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := E) Q _).2 ((hmem Q _).1 hp)
        change Q.valuation E (algebraMap F E x⁻¹) < 1 at hlt
        rw [map_inv₀, map_inv₀] at hlt
        have hx0 : Q.valuation E (algebraMap F E x) ≠ 0 := by
          rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap F E).injective]
          rintro rfl
          exact hxA A.zero_mem
        exact absurd hx (not_le.2 ((inv_lt_one₀ (zero_lt_iff.2 hx0)).1 hlt))
      · intro hx
        have := HeightOneSpectrum.valuation_le_one (K := E) Q (algebraMap A C ⟨x, hx⟩)
        exact this
    have hH : HenselianLocalRing (w.valuationSubring.comap (algebraMap F E)) := by
      rw [h1]
      infer_instance
    exact (hU F E (Algebra.IsAlgebraic.of_finite F E) _ _ hH (h1.trans h2.symm)).symm
  have hequiv : ∀ Q : HeightOneSpectrum C, w.IsEquiv (Q.valuation E) := fun Q =>
    (Valuation.isEquiv_iff_valuationSubring _ _).2 (huniq Q).symm
  obtain ⟨P, w044968, w956083⟩ : ∃ P : Ideal C, P.IsMaximal ∧ P.LiesOver p := by
    have : Module.IsTorsionFree A C := IsIntegralClosure.isTorsionFree A E
    have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A E
    obtain ⟨⟨P, hP, w430147⟩⟩ := Ideal.nonempty_primesOver (S := C) p
    exact ⟨P, Ideal.isMaximal_of_mem_primesOver ⟨hP, w430147⟩, w430147⟩
  have hP0 : P ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
  let w996845 : HeightOneSpectrum C := ⟨P, w044968.isPrime, hP0⟩
  have w675161 : ∀ Q : Ideal C, Q ∈ p.primesOver C → Q = P := by
    intro Q hQ
    have := hQ.1
    have := hQ.2
    have w307765 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q
    have h := HeightOneSpectrum.valuationSubring_valuation_injective (R := C) E
      ((huniq ⟨Q, hQ.1, w307765⟩).trans (huniq w996845).symm)
    exact congrArg HeightOneSpectrum.asIdeal h
  have hef : P.ramificationIdx A * P.inertiaDeg A = l := by
    have hsum := Ideal.sum_ramification_inertia_eq_finrank p C
    rw [w045884] at hsum
    rw [← hsum, Finset.sum_eq_single (⟨P, w044968.isPrime, w956083⟩ : p.primesOver C)]
    · intro Q _ hQ
      exact absurd (Subtype.ext (w675161 Q.1 Q.2)) hQ
    · intro h
      exact absurd (Finset.mem_univ _) h
  rcases hl.eq_one_or_self_of_dvd _ (Dvd.intro _ hef) with he | he
  · have hf : P.inertiaDeg A = l := by rw [he, one_mul] at hef; exact hef
    let : Field (A ⧸ p) := Ideal.Quotient.field p
    let : Field (C ⧸ P) := Ideal.Quotient.field P
    have hfr : Module.finrank (A ⧸ p) (C ⧸ P) = l := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal p P]
      exact hf
    obtain ⟨a, ha0, hind⟩ := w105414    l hl hfr
    obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective a
    have w688398 : α ∉ P := fun h => ha0 (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have hv1 : ∀ y : C, y ∉ P → w (algebraMap C E y) = 1 := fun y hy =>
      (hequiv w996845).eq_one_iff_eq_one.2 ((HeightOneSpectrum.valuation_eq_one_iff_notMem w996845).2 hy)
    refine ⟨algebraMap C E α, fun h0 => w688398 ?_, Or.inr ⟨hv1 α w688398, fun c hle w313712 => ?_⟩⟩
    · rw [(IsFractionRing.injective C E) (h0.trans (map_zero _).symm)]
      exact P.zero_mem
    let b : ℕ → A := fun i => if h : c i ∈ A then ⟨c i, h⟩ else 0
    have hb : ∀ i ∈ range l, algebraMap A F (b i) = c i := fun i hi => by
      simp [b, (hA _).1 (hle i hi)]
    let s : C := ∑ i ∈ range l, algebraMap A C (b i) * α ^ i
    have hs : algebraMap C E s =
        ∑ i ∈ range l, algebraMap F E (c i) * (algebraMap C E α) ^ i := by
      simp only [s, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hb i hi, ← IsScalarTower.algebraMap_apply A C E]
      rfl
    rw [← hs]
    refine hv1 s fun hsP => ?_
    obtain ⟨j, hj, hj1⟩ := w313712
    have w062960 : ∑ i ∈ range l, algebraMap (A ⧸ p) (C ⧸ P) (Ideal.Quotient.mk p (b i)) *
        (Ideal.Quotient.mk P α) ^ i = 0 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem] at hsP
      simpa [s, map_sum, map_mul, map_pow] using hsP
    have hbj : algebraMap A C (b j) ∈ w996845.asIdeal :=
      (hmem w996845 (b j)).1 (Ideal.Quotient.eq_zero_iff_mem.1 (hind _ w062960 j hj))
    have hlt := (HeightOneSpectrum.valuation_lt_one_iff_mem w996845 (K := E) _).2 hbj
    rw [← (hequiv w996845).lt_one_iff_lt_one] at hlt
    have : ((algebraMap A C (b j) : C) : E) = algebraMap F E (c j) := by rw [← hb j hj]; rfl
    have hlt' : w (algebraMap F E (c j)) < 1 := by
      convert hlt using 2
      exact this.symm
    rw [hj1] at hlt'
    exact lt_irrefl _ hlt'
  · obtain ⟨π', hπ'⟩ := w996845.intValuation_exists_uniformizer
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
    have w120795 : ∀ a : A, algebraMap F E (a : F) = algebraMap C E (algebraMap A C a) := fun a => by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A F E]
      rfl
    have w679872 : Function.Injective (algebraMap A C) := by
      intro x y hxy
      apply IsFractionRing.injective A F
      apply (algebraMap F E).injective
      exact (w120795 x).trans ((congrArg _ hxy).trans (w120795 y).symm)
    have w639494 : p.map (algebraMap A C) ≠ ⊥ := by
      intro h
      apply hp0
      rw [eq_bot_iff] at h ⊢
      intro x hx
      have := h (Ideal.mem_map_of_mem _ hx)
      rw [Ideal.mem_bot, map_eq_zero_iff _ w679872] at this
      exact (Ideal.mem_bot).2 this
    have w512497 : w996845.intValuation (algebraMap A C ϖ) = WithZero.exp (-(l : ℤ)) := by
      have h0 : algebraMap A C ϖ ≠ 0 := (map_ne_zero_iff _ w679872).2 hϖ.ne_zero
      have w477261 : Ideal.span {algebraMap A C ϖ} = p.map (algebraMap A C) := by
        rw [w218842, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
      rw [w996845.intValuation_eq_exp_neg_multiplicity h0, w477261]
      change WithZero.exp (-(multiplicity P (p.map (algebraMap A C)) : ℤ)) = _
      rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P w639494, he]
    have hunit : ∀ u : Aˣ, w996845.valuation E (algebraMap F E ((u : A) : F)) = 1 := by
      intro u
      rw [w120795, HeightOneSpectrum.valuation_eq_one_iff_notMem]
      intro hu
      exact w996845.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hu ((u.isUnit).map _))
    have w057364 : ∀ a : A, a ≠ 0 → ∃ n : ℕ,
        w996845.valuation E (algebraMap F E (a : F)) = WithZero.exp (-((l * n : ℕ) : ℤ)) := by
      intro a ha
      obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
      refine ⟨n, ?_⟩
      have hsplit : ((↑u * ϖ ^ n : A) : F) = ((u : A) : F) * ((ϖ : A) : F) ^ n := by
        push_cast
        rfl
      rw [hsplit, map_mul, map_mul, hunit, one_mul, map_pow, map_pow, w120795 ϖ,
        HeightOneSpectrum.valuation_of_algebraMap, w512497, ← WithZero.exp_nsmul]
      congr 1
      simp only [smul_neg, nsmul_eq_mul, Nat.cast_mul]
      ring
    have w452736 : π' ≠ 0 := by
      rintro rfl
      rw [map_zero] at hπ'
      exact WithZero.exp_ne_zero hπ'.symm
    have w029613 : w996845.valuation E (algebraMap C E π') = WithZero.exp (-1) := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, hπ']
    refine ⟨algebraMap C E π', (map_ne_zero_iff _ (IsFractionRing.injective C E)).2 w452736,
      Or.inl ?_⟩
    intro i hi c heq
    obtain ⟨w802658, w425870⟩ := Finset.mem_Ioo.1 hi
    rw [(hequiv w996845).eq_iff, map_pow, w029613, ← WithZero.exp_nsmul] at heq
    rcases eq_or_ne c 0 with rfl | hc
    · rw [map_zero, map_zero] at heq
      exact WithZero.exp_ne_zero heq
    have hcontra : ∀ n : ℕ, (i : ℤ) ≠ ((l * n : ℕ) : ℤ) ∧ (i : ℤ) ≠ -((l * n : ℕ) : ℤ) := by
      intro n
      rcases n with _ | n
      · simp only [mul_zero, Nat.cast_zero, neg_zero]
        omega
      · have : l ≤ l * (n + 1) := Nat.le_mul_of_pos_right l n.succ_pos
        constructor <;> push_cast at this ⊢ <;> nlinarith
    rcases A.mem_or_inv_mem c with w970366 | w970366
    · obtain ⟨n, hn⟩ := w057364 ⟨c, w970366⟩ (fun h => hc (congrArg Subtype.val h))
      rw [show ((⟨c, w970366⟩ : A) : F) = c from rfl] at hn
      rw [hn, WithZero.exp_inj, smul_neg, nsmul_eq_mul, mul_one, neg_inj] at heq
      exact (hcontra n).1 heq
    · obtain ⟨n, hn⟩ := w057364 ⟨c⁻¹, w970366⟩ (fun h => hc (inv_eq_zero.1 (congrArg Subtype.val h)))
      rw [show ((⟨c⁻¹, w970366⟩ : A) : F) = c⁻¹ from rfl, map_inv₀, map_inv₀] at hn
      have hn' : w996845.valuation E (algebraMap F E c) = WithZero.exp ((l * n : ℕ) : ℤ) := by
        rw [← inv_inv (w996845.valuation E (algebraMap F E c)), hn, ← WithZero.exp_neg, neg_neg]
      rw [hn', WithZero.exp_inj, smul_neg, nsmul_eq_mul, mul_one] at heq
      exact (hcontra n).2 (by linarith)

end Core

theorem w915025 : w836727 := by
  intro hU L' K _ _ _ _ l hl F M O w630093 w257657 w476806 hrank
  set E := IntermediateField.extendScalars w630093
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L' F).injective
  have hfin : Module.finrank F E = l := by
    rw [← IntermediateField.relfinrank_eq_finrank_of_le w630093]
    exact hrank
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (hfin ▸ hl.pos)
  let w : Valuation E O.ValueGroup := O.valuation.comap (algebraMap E K)
  have hw : ∀ x : E, w x = O.valuation (x : K) := fun x => rfl
  have hA : ∀ x : F, w (algebraMap F E x) ≤ 1 ↔ x ∈ O.comap (algebraMap F K) := by
    intro x
    rw [hw, ValuationSubring.mem_comap, ValuationSubring.valuation_le_one_iff]
    rfl
  obtain ⟨α, hα0, h⟩ := w477752 hU l hl hfin (O.comap (algebraMap F K)) w hA
  refine ⟨(α : K), (IntermediateField.mem_extendScalars w630093).1 α.2, by simpa using hα0, ?_⟩
  rcases h with h | ⟨h1, h⟩
  · left
    intro i hi c hc
    have := h i hi ⟨c, hc⟩
    rwa [hw, hw] at this
  · right
    refine ⟨(hw α).symm.trans h1, fun a ha hle w313712 => ?_⟩
    have := h (fun i => ⟨a i, ha i⟩) (fun i hi => by rw [hw]; exact hle i hi)
      (by obtain ⟨j, hj, h1⟩ := w313712; exact ⟨j, hj, by rw [hw]; exact h1⟩)
    rw [hw] at this
    convert this using 2
    push_cast
    rfl

end w439130.w611278
