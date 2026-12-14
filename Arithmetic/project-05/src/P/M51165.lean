import Mathlib.RepresentationTheory.Basic
import P.M84228
import P.M39056

section
open w403962.v227629
namespace w403962.w864268

open NumberField
variable {K : w982096} [NumberField K]

theorem w152893 (w : w877358 K) : Nonempty (w922753 w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, w683248, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
  let e : w456366 →+* PadicAlgCl p :=
    (IsAlgClosed.lift : w456366 →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 w456366) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K)
      (𝓞 w456366))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 w456366), R.IsPrime → (p : 𝓞 w456366) ∈ R → ∀ n : ℤ,
      (n : 𝓞 w456366) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 w911673 n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using w911673))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 w456366) ∈ w877358.w528970 e := by
    change ‖e ((p : 𝓞 w456366) : w456366)‖ < 1
    rw [show ((p : 𝓞 w456366) : w456366) = p from map_natCast
      (algebraMap (𝓞 w456366) w456366) p, map_natCast,
      v106995.w013709]
  have w066881 : (p : 𝓞 w456366) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at w683248
  obtain ⟨g, hg⟩ := w474864 ℚ (w877358.w528970 e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime w066881])
  exact ⟨⟨p, e.comp (g : w456366 →+* w456366), fun z => by
    rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem w922753.w522751 {w : w877358 K} (E : w922753 w) (n : ℤ) :
    w898583 w n ↔ (E.p : ℤ) ∣ n := by
  rw [w898583, E.above, show (((n : 𝓞 K) : K) : w456366) = n from map_intCast
    (algebraMap (𝓞 K) w456366) n,
    map_intCast, w877358.w905357, Padic.norm_intCast_lt_one_iff]

theorem w025839 {n : ℕ} (hn : n ≠ 0) :
    ∃ S : Finset (w877358 K), (∀ w, w ∈ S ↔ w898583 w n) ∧
    ∏ w ∈ S, w317272 w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : w877358 K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, w898583, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open NumberField
variable {K : w982096} [NumberField K]

theorem w494392 {c : w456366} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : w877358 K | ∃ E : w922753 w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 w456366, (x : w456366) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := w025839 (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.w522751, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff,
    ← w877358.w905357,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 w456366) w456366),
      ← eq_intCast (algebraMap ℤ (𝓞 w456366)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE
    (w877358.w914980 E.e d)

theorem w336807 (z : w456366) :
    {w : w877358 K | ∃ g, w908950 w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ w456366).2
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : w456366 | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite w456366).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    w494392 (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : w456366 →+* w456366).toIntAlgHom,
    ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (w877358.w865033 (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : w456366 →+* w456366).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem w028083 {N : Subgroup (w558530 K)} (ho : w984971 N) :
    {w : w877358 K | ∃ g, w908950 w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => w336807 (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open NumberField
variable {K : w982096}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M']
  [Group Γ] {ρ : Representation R (w558530 K) M} {ρ' : Representation R (w558530 K) M'}
  {e : M →+ M' →+ Additive w456366ˣ} {i : Γ →* w558530 K}
variable [NumberField K] [Finite M] {w : w877358 K} {E : w922753 w}

theorem w312785 {N : Subgroup (w558530 K)} (ho : w984971 N) :
    {w : w877358 K | ∃ g, w908950 w g ∧ g ∉ N}.Finite :=
  w028083 ho

end

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open NumberField
variable {K : w982096}
variable [NumberField K] {w : w877358 K}

theorem w859388 (E : w922753 w) {N q : ℕ} (hw : ¬ w898583 w N)
    {g : RingAut w456366} (hg : w171965 E.e q g)
    {z : w456366} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.w522751, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (w877358.w546382 hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (w877358.w034869 hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open NumberField
variable {K : w982096} [NumberField K] {w : w877358 K}

theorem w040510 (E : w922753 w) {N : ℕ} (hw : ¬ w898583 w N)
    {g : w558530 K} (hg : E.w979290 g) {z : w456366}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using w859388 E hw hg hz

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open NumberField IsDedekindDomain WithZero
variable {K : w982096} [NumberField K] {w : w877358 K}

theorem w656494 (E : w922753 w) :
    w877358.w980628 (E.e.comp (algebraMap K w456366)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem w986125 (E : w922753 w) {a : K} :
    w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := w877358.w309306 (E.e.comp (algebraMap K w456366)) (z := a)
  rwa [w656494] at this

end w403962.w864268

end
