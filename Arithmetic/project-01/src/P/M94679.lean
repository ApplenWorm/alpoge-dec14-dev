import Mathlib
set_option autoImplicit false

namespace w341306.w424436
open NumberField IsDedekindDomain Module Matrix
variable {L : Type} [Field L] [NumberField L] {y : L}
theorem v236714 {R : Type} [CommRing R] (P : Ideal R) [h : P.IsPrime] (N : ℕ) : N ≠ 0 → (N : R) ∈ P → ∃ p, p.Prime ∧ p ∣ N ∧ (p : R) ∈ P := by
  induction N using induction_on_primes with
  | zero => exact fun n => absurd rfl n
  | one => exact fun _ m => absurd ((Ideal.eq_top_iff_one P).2 (Nat.cast_one (R := R) ▸ m)) h.ne_top
  | prime_mul p a hp ih =>
    intro n m
    rw [Nat.cast_mul] at m
    exact (h.mem_or_mem m).elim (fun q => ⟨p, hp, dvd_mul_right p a, q⟩) fun q => (ih (right_ne_zero_of_mul n) q).imp fun _ u => ⟨u.1, u.2.1.mul_left p, u.2.2⟩
omit [NumberField L] in
theorem w628036 {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 L)) [h : P.IsPrime] (m : (p : 𝓞 L) ∈ P) : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) :=
  ⟨h, ⟨(PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible).eq_of_le (Ideal.comap_ne_top _ h.ne_top)
    ((Ideal.span_singleton_le_iff_mem _).2 (show algebraMap ℤ (𝓞 L) p ∈ P by rwa [map_natCast]))⟩⟩
variable (h : ∀ z : L, IsIntegral ℤ z → ∃ t : ℤ, Algebra.trace ℚ L (z * y) = t)
include h
theorem v122109 : IsIntegral ℤ ((discr L : L) * y) := by
  classical
  let b := integralBasis L
  have hb : ∀ i, IsIntegral ℤ (b i) := fun i => integralBasis_apply L i ▸ RingOfIntegers.isIntegral_coe _
  have e := congrArg ((Algebra.traceMatrix ℚ b).adjugate *ᵥ ·) (Algebra.traceMatrix_of_basis_mulVec b y)
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at e
  rw [← Algebra.discr_def, ← coe_discr] at e
  rw [← b.sum_equivFun y, Finset.mul_sum]
  refine .sum _ fun i _ => ?_
  rw [Algebra.smul_def, ← mul_assoc, ← map_intCast (algebraMap ℚ L), ← map_mul]
  refine .mul (.algebraMap ((congrFun e i).symm ▸ .sum _ fun j _ => .mul ?_ ?_ : IsIntegral ℤ (((discr L : ℚ) • b.equivFun y) i))) (hb i)
  · beta_reduce
    rw [adjugate_apply]
    refine .det fun k l => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [isIntegral_one, isIntegral_zero, Algebra.isIntegral_trace ((hb k).mul (hb l))]
  · obtain ⟨t, ht⟩ := h _ (hb j)
    rw [mul_comm] at ht
    exact (congrArg (IsIntegral ℤ) ht).mpr (isIntegral_algebraMap (x := t))
theorem v224196 (N : ℕ) [IsGalois ℚ L] (k : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → y ∈ O) : IsIntegral ℤ (((finrank ℚ L * N : ℕ) : L) * y) := by
  obtain ⟨w, hw⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L (R := 𝓞 L) (((finrank ℚ L * N : ℕ) : L) * y) fun v => not_lt.1 fun c => by
    have le : ∀ (n : ℕ) (x : L), v.valuation L (n * x) ≤ v.valuation L x := fun n x => by
      rw [map_mul, ← map_natCast (algebraMap (𝓞 L) L)]
      exact mul_le_of_le_one_left' (v.valuation_le_one _)
    obtain ⟨p, hp, ⟨N, rfl⟩, m⟩ := v236714 v.asIdeal N (fun z => by simp [z] at c) (by_contra fun n => c.not_ge ((le _ y).trans (k (v.valuation L).valuationSubring
      ((v.valuation L).isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.1 (map_natCast (algebraMap (𝓞 L) L) N ▸ v.valuation_eq_one_iff_notMem.2 n)))))
    obtain ⟨a, n, nd, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (finrank_pos (R := ℚ) (M := L)).ne' p hp.ne_one
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = p ^ a * p := ⟨_, rfl⟩
    have q0 : q ≠ 0 := hq ▸ mul_ne_zero (pow_ne_zero a hp.ne_zero) hp.ne_zero
    have w087246 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 q0
    have c' : 1 < v.valuation L (q * y) := c.trans_le ((congrArg _ (by rw [e, hq]; push_cast; ring)).trans_le (le (n * N) _))
    have w253539 : y ≠ 0 := fun z => by simp [z] at c'
    obtain ⟨s, d, u⟩ := v.exists_primeCompl_mul_eq_of_integer ((q : L) * y)⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ c'.le)
    let J : Ideal (𝓞 L) :=
      { carrier := {x | ∀ z : L, IsIntegral ℤ z → Algebra.trace ℚ L (z * algebraMap (𝓞 L) L x / q) ∈ (algebraMap ℤ ℚ).range}
        add_mem' := fun f g z i => by rw [map_add, mul_add, add_div, map_add]; exact add_mem (f z i) (g z i)
        zero_mem' := fun z _ => by rw [map_zero, mul_zero, zero_div, map_zero]; exact zero_mem _
        smul_mem' := fun c x f z i => by rw [smul_eq_mul, map_mul, ← mul_assoc]; exact f _ (i.mul c.isIntegral_coe) }
    obtain ⟨Q, hQ, l⟩ := J.exists_le_maximal fun z => by
      obtain ⟨t, ht⟩ := (Ideal.eq_top_iff_one J).1 z 1 isIntegral_one
      rw [map_one, mul_one, one_div, ← map_natCast (algebraMap ℚ L), ← map_inv₀, Algebra.trace_algebraMap, nsmul_eq_mul, eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.2 q0), eq_intCast] at ht
      have : (q : ℤ) ∣ finrank ℚ L := ⟨t, by rw [mul_comm]; exact_mod_cast ht.symm⟩
      rw [Int.natCast_dvd_natCast, e, hq] at this
      exact nd (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) this)
    have w246276 : ((p : 𝓞 L)) ^ (a + 1) ∈ J := fun z i => by
      rw [← Nat.cast_pow, pow_succ, ← hq, map_natCast, mul_div_cancel_right₀ _ w087246]
      exact IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace i)
    obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq ℤ ℚ L (𝓞 L) (w628036 hp Q (hQ.isPrime.mem_of_pow_mem _ (l w246276))) (w628036 hp v.asIdeal m)
    refine d.2 (hσ.le (l fun z i => ?_))
    obtain ⟨t, ht⟩ := h _ ((i.map σ.symm.toRingEquiv.toRingHom.toIntAlgHom).mul s.isIntegral_coe)
    refine ⟨t, ht.symm.trans ((Algebra.trace_eq_of_algEquiv σ _).symm.trans (congrArg _ ?_))⟩
    have w : algebraMap (𝓞 L) L s * y = algebraMap (𝓞 L) L d / q := by
      rw [← u]
      field_simp
    rw [mul_assoc, w, map_mul, map_div₀, map_natCast, mul_div_assoc]
    exact congrArg₂ (fun a b => a * (b / (q : L))) (σ.apply_symm_apply z) (algebraMap_galRestrict_apply ℤ σ d.1).symm
  exact hw ▸ w.isIntegral_coe
end w341306.w424436
