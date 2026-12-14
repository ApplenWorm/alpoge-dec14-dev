import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w677532

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

theorem approx {K R : Type} [Field K] [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] (s : Finset (HeightOneSpectrum R)) (x : HeightOneSpectrum R → K)
    {c : K} (hc : c ≠ 0) :
    ∃ f : K, (∀ v ∈ s, v.valuation K (c * (f - x v)) ≤ 1) ∧
      ∀ v ∉ s, v.valuation K f ≤ 1 := by
  classical
  obtain ⟨⟨d, hd⟩, hdx⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) (s.image x)
  have hy : ∀ v ∈ s, ∃ r : R, algebraMap R K r = algebraMap R K d * x v := by
    intro v w573381
    obtain ⟨r, hr⟩ := hdx (x v) (Finset.mem_image_of_mem x w573381)
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  choose! y hy using hy
  have w579870 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  set D : K := algebraMap R K d with hD
  have hD0 : D ≠ 0 := by
    rw [hD]; exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd)
  have w477261 : Ideal.span {d} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact w579870
  set T : Finset (HeightOneSpectrum R) := s ∪ (Ideal.finite_factors w477261).toFinset with hT
  have hM : ∀ v : HeightOneSpectrum R, ∃ k : ℕ,
      exp (-(k : ℤ)) < v.valuation K D * (v.valuation K c)⁻¹ ∧
      exp (-(k : ℤ)) < v.valuation K D := by
    intro v
    apply exists_exp_neg_natCast_lt_and_lt
    · exact mul_ne_zero ((Valuation.ne_zero_iff _).2 hD0)
        (inv_ne_zero ((Valuation.ne_zero_iff _).2 hc))
    · exact (Valuation.ne_zero_iff _).2 hD0
  choose M hM using hM
  set N : ℕ := ∑ v ∈ T, M v with hN
  obtain ⟨g, hg⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
    (fun v => v.asIdeal) (fun _ => N) (fun v _ => v.prime)
    (fun v _ w _ h e => h (HeightOneSpectrum.ext e))
    (fun v => if v.1 ∈ s then y v.1 else 0)
  have hbound : ∀ v ∈ T, ∀ r : R, r ∈ v.asIdeal ^ N →
      v.valuation K (algebraMap R K r) ≤ exp (-((M v : ℕ) : ℤ)) := by
    intro v w573381 r hr
    rw [valuation_of_algebraMap]
    refine le_trans ((intValuation_le_pow_iff_mem v r N).2 hr) ?_
    rw [exp_le_exp, neg_le_neg_iff, Int.ofNat_le]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) w573381
  refine ⟨algebraMap R K g / D, fun v w573381 => ?_, fun v w573381 => ?_⟩
  · have w674706 : v ∈ T := Finset.mem_union_left _ w573381
    have w247319 := hg v w674706
    simp only [w573381, ↓reduceIte] at w247319
    have key : c * (algebraMap R K g / D - x v) * D = c * algebraMap R K (g - y v) := by
      rw [map_sub, hy v w573381]; field_simp
    have w144612 : v.valuation K c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
    have w675665 : v.valuation K D ≠ 0 := (Valuation.ne_zero_iff _).2 hD0
    have h3 : v.valuation K (c * (algebraMap R K g / D - x v)) * v.valuation K D ≤
        v.valuation K D := by
      rw [← map_mul, key, map_mul]
      calc v.valuation K c * v.valuation K (algebraMap R K (g - y v))
          ≤ v.valuation K c * (v.valuation K D * (v.valuation K c)⁻¹) :=
            by gcongr; exact (hbound v w674706 _ w247319).trans (hM v).1.le
        _ = v.valuation K D := by
            rw [mul_comm, mul_assoc, inv_mul_cancel₀ w144612, mul_one]
    calc v.valuation K (c * (algebraMap R K g / D - x v))
        = v.valuation K (c * (algebraMap R K g / D - x v)) * v.valuation K D *
            (v.valuation K D)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ w675665, mul_one]
      _ ≤ v.valuation K D * (v.valuation K D)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ w675665
  · have w675665 : v.valuation K D ≠ 0 := (Valuation.ne_zero_iff _).2 hD0
    have h3 : v.valuation K (algebraMap R K g) ≤ v.valuation K D := by
      by_cases w674706 : v ∈ T
      · have w247319 := hg v w674706
        simp only [w573381, ↓reduceIte, sub_zero] at w247319
        exact (hbound v w674706 g w247319).trans (hM v).2.le
      · have w672845 : d ∉ v.asIdeal := by
          intro w672845
          apply w674706
          rw [hT, Finset.mem_union, Set.Finite.mem_toFinset]
          exact Or.inr (Ideal.dvd_span_singleton.2 w672845)
        rw [hD, valuation_of_algebraMap (K := K) v d,
          (intValuation_eq_one_iff_mem_primeCompl v d).2 w672845]
        exact valuation_le_one v g
    have key : v.valuation K (algebraMap R K g / D) * v.valuation K D =
        v.valuation K (algebraMap R K g) := by
      rw [← map_mul, div_mul_cancel₀ _ hD0]
    calc v.valuation K (algebraMap R K g / D)
        = v.valuation K (algebraMap R K g / D) * v.valuation K D *
            (v.valuation K D)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ w675665, mul_one]
      _ ≤ v.valuation K D * (v.valuation K D)⁻¹ := by rw [key]; gcongr
      _ = 1 := mul_inv_cancel₀ w675665

theorem w718779 {K : Type} [Field K] {A : Subring K} [IsDedekindDomain A]
    [IsFractionRing A K] (W : ValuationSubring K) (hW : (A : Set K) ⊆ W) (htop : W ≠ ⊤) :
    ∃ v : HeightOneSpectrum A, W = (v.valuation K).valuationSubring := by
  classical
  have w399561 : ∀ a : A, W.valuation (a : K) ≤ 1 := fun a =>
    (W.valuation_le_one_iff _).2 (hW a.2)
  let p : Ideal A :=
    { carrier := {a | W.valuation (a : K) < 1}
      add_mem' := fun {a b} ha hb => by
        show W.valuation ((a : K) + b) < 1
        exact lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt ha hb)
      zero_mem' := by show W.valuation ((0 : A) : K) < 1; simp
      smul_mem' := fun r a ha => by
        show W.valuation ((r : K) * a) < 1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (w399561 r)) ha }
  have hmem : ∀ a : A, a ∈ p ↔ W.valuation (a : K) < 1 := fun a => Iff.rfl
  have hp : p.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one, hmem]; simp
    · intro a b hab
      rw [hmem, Subring.coe_mul, map_mul] at hab
      rw [hmem, hmem]
      by_contra h
      push Not at h
      have ha := le_antisymm (w399561 a) h.1
      have hb := le_antisymm (w399561 b) h.2
      rw [ha, hb, one_mul] at hab
      exact lt_irrefl _ hab
  obtain ⟨x, hx⟩ : ∃ x, x ∉ W := by
    by_contra h
    push Not at h
    exact htop (top_unique fun y _ => h y)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ W.zero_mem)
  have hxv : 1 < W.valuation x := by
    rw [← not_le, W.valuation_le_one_iff]; exact hx
  obtain ⟨n, e, he, w713276⟩ := IsFractionRing.div_surjective (A := A) x⁻¹
  have he0 : algebraMap A K e ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors he
  have hn : algebraMap A K n = x⁻¹ * algebraMap A K e := by
    rw [← w713276, div_mul_cancel₀ _ he0]
  have w143865 : n ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, mul_eq_zero] at hn
    exact hn.elim (inv_ne_zero hx0) he0
  have hnp : n ∈ p := by
    rw [hmem]
    change W.valuation (algebraMap A K n) < 1
    rw [hn, map_mul, map_inv₀]
    calc (W.valuation x)⁻¹ * W.valuation (algebraMap A K e) ≤ (W.valuation x)⁻¹ :=
          mul_le_of_le_one_right' (w399561 e)
      _ < 1 := inv_lt_one_of_one_lt₀ hxv
  have hbot : p ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hnp
    exact w143865 hnp
  let v : HeightOneSpectrum A := ⟨p, hp, hbot⟩
  refine ⟨v, ?_⟩
  have hsub : v.valuationSubringAtPrime K ≤ W := by
    rintro y ⟨a, s, hs, rfl⟩
    have hs1 : W.valuation (s : K) = 1 := le_antisymm (w399561 s) (not_lt.1 hs)
    rw [← W.valuation_le_one_iff, map_mul, map_inv₀]
    change W.valuation (a : K) * (W.valuation (s : K))⁻¹ ≤ 1
    rw [hs1, inv_one, mul_one]
    exact w399561 a
  rw [← valuationSubringAtPrime_eq_valuationSubring]
  exact (ValuationSubring.eq_of_le_of_ne_top _ hsub htop).symm

end w677532

theorem w677532 : w595859 := by
  intro _ K _ A hA hK S a c hS
  classical
  by_cases hc : c = 0
  · exact ⟨0, fun P _ => by simp [hc], fun P _ _ => P.zero_mem⟩
  let s : Finset (IsDedekindDomain.HeightOneSpectrum A) :=
    S.preimage (fun v => (v.valuation K).valuationSubring)
      (IsDedekindDomain.HeightOneSpectrum.valuationSubring_valuation_injective K).injOn
  obtain ⟨f, h1, h2⟩ :=
    w677532.approx s (fun v => a (v.valuation K).valuationSubring) hc
  refine ⟨f, fun P hP => ?_, fun P hP w261986 => ?_⟩
  · by_cases htop : P = ⊤
    · subst htop; exact ValuationSubring.mem_top _
    obtain ⟨v, rfl⟩ := w677532.w718779 P (hS P hP) htop
    have w573381 : v ∈ s := by simp only [s, Finset.mem_preimage]; exact hP
    exact (Valuation.mem_valuationSubring_iff _ _).2 (h1 v w573381)
  · by_cases htop : P = ⊤
    · subst htop; exact ValuationSubring.mem_top _
    obtain ⟨v, rfl⟩ := w677532.w718779 P w261986 htop
    have w573381 : v ∉ s := by simp only [s, Finset.mem_preimage]; exact hP
    exact (Valuation.mem_valuationSubring_iff _ _).2 (h2 v w573381)

end w439130.w285463
