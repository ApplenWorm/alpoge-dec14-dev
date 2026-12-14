import Mathlib

set_option autoImplicit false

namespace w581521.v974137.T
open Polynomial

theorem w317477 {R V : Type*} [CommRing R] [CommRing V] [IsLocalRing V] {p : ℕ} (hp : p.Prime) (φ : R →+* R)
    (hφ : ∀ f, ∃ g h, φ f = g ^ p + p * h) (x x' : R →+* V) (h : x.comp φ = x) (h' : x'.comp φ = x')
    (hV : (p : V) ∈ IsLocalRing.maximalIdeal V) (hm : ∀ f, x f - x' f ∈ IsLocalRing.maximalIdeal V)
    (fg : (Ideal.span (Set.range fun f => x f - x' f)).FG) : x = x' := by
  have mem : ∀ f, x f - x' f ∈ Ideal.span (Set.range fun f => x f - x' f) := fun f => Ideal.subset_span ⟨f, rfl⟩
  have h0 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal V) _ fg
    (Ideal.span_le.mpr ?_) (IsLocalRing.maximalIdeal_le_jacobson _)
  · exact RingHom.ext fun f => sub_eq_zero.mp (Ideal.mem_bot.mp (h0 ▸ mem f))
  rintro _ ⟨f, rfl⟩
  obtain ⟨g, k, e⟩ := hφ f
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (x' g) (x g - x' g)
  obtain ⟨n, hn⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have e1 : x f = x g ^ p + p * x k := by rw [← RingHom.congr_fun h f, RingHom.comp_apply, e]; simp
  have e2 : x' f = x' g ^ p + p * x' k := by rw [← RingHom.congr_fun h' f, RingHom.comp_apply, e]; simp
  rw [add_sub_cancel] at hr
  have w694113 : x f - x' f = (x g - x' g) * ((x g - x' g) ^ n * (x g - x' g)) +
      p * (x' g * r * (x g - x' g) + (x k - x' k)) := by
    rw [e1, e2, hr, ← pow_succ, ← pow_succ', ← hn]; ring
  show x f - x' f ∈ _
  rw [w694113]
  exact add_mem (Ideal.mul_mem_mul (hm g) (Ideal.mul_mem_left _ _ (mem g)))
    (Ideal.mul_mem_mul hV (add_mem (Ideal.mul_mem_left _ _ (mem g)) (mem k)))

theorem v498322 {O O' : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CommRing O'] [Algebra O O'] {p : ℕ} (hp : 0 < p)
    (x : O') (hx : ∀ g : O[X], g.natDegree < p → (∃ i, IsUnit (g.coeff i)) → IsUnit (aeval x g))
    {f : O[X]} (hf : f.Monic) (hd : f.natDegree = p) : aeval x (derivative f) ∣ (p : O') := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have top : (derivative f).coeff n = (n.succ : ℕ) := by
    rw [coeff_derivative, ← Nat.succ_eq_add_one, ← hd, hf.coeff_natDegree, one_mul, hd]; push_cast; rfl
  have dg : (derivative f).natDegree < n.succ := hd ▸ natDegree_derivative_lt (hd ▸ hp.ne')
  obtain ⟨j, hj⟩ : ∃ j, ∀ i ∈ Finset.range n.succ, (derivative f).coeff j ∣ (derivative f).coeff i := by
    induction Finset.range n.succ using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s _ ih =>
      obtain ⟨j, hj⟩ := ih
      rcases ValuationRing.dvd_total ((derivative f).coeff j) ((derivative f).coeff a) with h | h
      · exact ⟨j, (Finset.forall_mem_insert ..).mpr ⟨h, hj⟩⟩
      · exact ⟨a, (Finset.forall_mem_insert ..).mpr ⟨dvd_rfl, fun i hi => h.trans (hj i hi)⟩⟩
  have w269440 : ∀ i, (derivative f).coeff j ∣ (derivative f).coeff i := fun i => by
    by_cases hi : i < n.succ
    · exact hj i (Finset.mem_range.mpr hi)
    · rw [coeff_eq_zero_of_natDegree_lt (dg.trans_le (not_lt.mp hi))]; exact dvd_zero _
  have d2 : algebraMap O O' ((derivative f).coeff j) ∣ (n.succ : ℕ) := by
    rw [← map_natCast (algebraMap O O'), ← top]; exact map_dvd _ (w269440 n)
  by_cases c0 : (derivative f).coeff j = 0
  · rw [c0, map_zero] at d2; exact (dvd_zero _).trans d2
  obtain ⟨g, hg⟩ := (C_dvd_iff_dvd_coeff _ _).mpr w269440
  have g1 : g.coeff j = 1 := mul_left_cancel₀ c0 (by rw [← coeff_C_mul, ← hg, mul_one])
  have g2 : g.natDegree < n.succ := by rwa [hg, natDegree_C_mul c0] at dg
  rw [hg, map_mul, aeval_C]
  exact (hx g g2 ⟨j, g1 ▸ isUnit_one⟩).mul_right_dvd.mpr d2

theorem w038255 {A K : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
    [IsFractionRing A K] (x : K) (h : ∀ (P : Ideal A) [P.IsPrime], IsDiscreteValuationRing (Localization.AtPrime P) →
      ∃ t ∉ P, t • x ∈ (1 : Submodule A K)) : x ∈ (1 : Submodule A K) := by
  by_contra hx
  let I : K → Ideal A := fun y => (1 : Submodule A K).comap (LinearMap.toSpanSingleton A K y)
  have hI : ∀ y t, t ∈ I y ↔ t • y ∈ (1 : Submodule A K) := fun y t => Iff.rfl
  obtain ⟨_, ⟨y, hy, hxy, rfl⟩, hm⟩ := set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing A›
    {P | ∃ y, y ∉ (1 : Submodule A K) ∧ I x ≤ I y ∧ I y = P} ⟨_, x, hx, le_rfl, rfl⟩
  haveI : (I y).IsPrime := ⟨(Ideal.ne_top_iff_one _).mpr fun e => hy (one_smul A y ▸ (hI y 1).mp e), fun {a b} e =>
    or_iff_not_imp_right.mpr fun hb => by
      have le : I y ≤ I (b • y) := fun t ht => (hI _ t).mpr (smul_comm b t y ▸ Submodule.smul_mem _ b ((hI y t).mp ht))
      rw [eq_of_le_of_not_lt le (hm _ ⟨b • y, hb, hxy.trans le, rfl⟩), hI, ← mul_smul]
      exact e⟩
  have inj := IsFractionRing.injective A K
  have w648101 : I y ≠ ⊥ := by
    obtain ⟨b, a, ha⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors A) y
    exact (Submodule.ne_bot_iff _).mpr ⟨b, Submodule.mem_one.mpr ⟨a, ha⟩, nonZeroDivisors.coe_ne_zero b⟩
  obtain ⟨π, hπ, s, hs, e⟩ : ∃ π ∈ I y, ∃ s ∉ I y, algebraMap A K s = π • y := by
    by_contra hn
    refine hy (Submodule.mem_one.mpr (IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_of_smul_mem_submodule
      (IsLocalization.coeSubmodule K (I y)) (fun e => w648101 (IsFractionRing.coeSubmodule_injective A K
        (e.trans (IsLocalization.coeSubmodule_bot K).symm))) ((IsNoetherian.noetherian _).map _) y ?_)))
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨s, hs⟩ := Submodule.mem_one.mp ((hI y q).mp hq)
    exact ⟨s, by_contra fun h => hn ⟨q, hq, s, h, hs⟩, hs.trans ((Algebra.smul_def _ _).trans (mul_comm _ _))⟩
  suffices k : (IsLocalRing.maximalIdeal (Localization.AtPrime (I y))).IsPrincipal by
    obtain ⟨t, ht, htx⟩ := h (I y) (((IsDiscreteValuationRing.TFAE (Localization.AtPrime (I y))
      (IsLocalization.AtPrime.not_isField A w648101 _)).out 1 5).mpr k)
    exact ht (hxy htx)
  refine ⟨algebraMap A _ π, ?_⟩
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun q hq => ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hπ))
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp ((hI y q).mp hq)
  have e2 : q * s = π * r := inj (by rw [map_mul, map_mul, e, hr, Algebra.smul_def, Algebra.smul_def]; ring)
  exact Ideal.mem_span_singleton.mpr ((IsLocalization.map_units _ (⟨s, hs⟩ : (I y).primeCompl)).dvd_mul_right.mp
    ⟨algebraMap A _ r, by rw [← map_mul, ← map_mul, ← e2]⟩)

theorem int {A K L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] {z : L} (hz : IsIntegral K z)
    (h : ∀ (P : Ideal A) [P.IsPrime], IsDiscreteValuationRing (Localization.AtPrime P) →
      ∃ t ∉ P, IsIntegral A (t • z)) : IsIntegral A z := by
  suffices k : ∀ i, (minpoly K z).coeff i ∈ (1 : Submodule A K) by
    obtain ⟨q, w087246, -, w105579⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap A K)
      (minpoly K z)).mpr fun i => Submodule.mem_one.mp (k i)) (minpoly.monic hz)
    exact ⟨q, w105579, by rw [← aeval_def, ← aeval_map_algebraMap K, w087246, minpoly.aeval]⟩
  refine fun i => w038255 _ fun P _ hP => ?_
  obtain ⟨t, ht, hi⟩ := h P hP
  have t0 : algebraMap A K t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr fun e => ht (e ▸ P.zero_mem)
  refine ⟨t ^ ((minpoly K z).natDegree - i), fun e => ht (‹P.IsPrime›.mem_of_pow_mem _ e),
    Submodule.mem_one.mpr ⟨(minpoly A (t • z)).coeff i, ?_⟩⟩
  rw [← coeff_map, ← minpoly.isIntegrallyClosed_eq_field_fractions' K hi, ← algebraMap_smul K t z,
    IsIntegrallyClosed.minpoly_smul t0 hz, coeff_scaleRoots, Algebra.smul_def, map_pow, mul_comm]

end w581521.v974137.T
