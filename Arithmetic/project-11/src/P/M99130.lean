import P.M41859

section

noncomputable section
open NumberField Module IsDedekindDomain
open scoped nonZeroDivisors

namespace w403962.w290609.v555161.w045889
open w702762

variable {K : Type} [Field K] [NumberField K]

def rep (c : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ := (ClassGroup.mk0_surjective c).choose

theorem w172956 (c : ClassGroup (𝓞 K)) : ClassGroup.mk0 (rep c) = c :=
  (ClassGroup.mk0_surjective c).choose_spec

theorem w903688 {l : ℕ} (c : ClassGroup (𝓞 K)) (hc : c ^ l = 1) :
    ((rep c : Ideal (𝓞 K)) ^ l).IsPrincipal := by
  have hmem : (rep c : Ideal (𝓞 K)) ^ l ∈ (Ideal (𝓞 K))⁰ := pow_mem (rep c).2 l
  rw [← ClassGroup.mk0_eq_one_iff hmem]
  have h : (⟨_, hmem⟩ : (Ideal (𝓞 K))⁰) = rep c ^ l := Subtype.ext (SubmonoidClass.coe_pow _ _).symm
  rw [h, map_pow, w172956, hc]

def gen (l : ℕ) (c : {c : ClassGroup (𝓞 K) // c ^ l = 1}) : 𝓞 K :=
  (Submodule.IsPrincipal.principal (self := w903688 c.1 c.2) _).choose

theorem w165772 (l : ℕ) (c : {c : ClassGroup (𝓞 K) // c ^ l = 1}) :
    (rep c.1 : Ideal (𝓞 K)) ^ l = Ideal.span {gen l c} :=
  (Submodule.IsPrincipal.principal (self := w903688 c.1 c.2) _).choose_spec

theorem w669664 (l : ℕ) (c : {c : ClassGroup (𝓞 K) // c ^ l = 1}) : gen l c ≠ 0 := by
  intro h
  have hmem : (rep c.1 : Ideal (𝓞 K)) ^ l ∈ (Ideal (𝓞 K))⁰ := pow_mem (rep c.1).2 l
  rw [w165772, h, Ideal.span_singleton_eq_bot.mpr rfl] at hmem
  exact nonZeroDivisors.ne_zero hmem rfl

theorem w618632 (m l : ℕ) (c : {c : ClassGroup (𝓞 K) // c ^ l = 1}) :
    w803152 m l (algebraMap (𝓞 K) K (gen l c)) := by
  intro w _
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  set k := (Associates.mk w.asIdeal).count (Associates.mk (rep c.1 : Ideal (𝓞 K))).factors
  refine ⟨π ^ k, ?_⟩
  have hI : Associates.mk (rep c.1 : Ideal (𝓞 K)) ≠ 0 :=
    Associates.mk_ne_zero.mpr (nonZeroDivisors.ne_zero (rep c.1).2)
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg _ (w669664 l c), ← w165772, Associates.mk_pow,
    Associates.count_pow hI w.associates_irreducible, map_pow, hπ, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul]
  congr 1
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

theorem w609011 (l : ℕ) (hl : 0 < l) (i j : {c : ClassGroup (𝓞 K) // c ^ l = 1})
    (h : ∃ y : K, algebraMap (𝓞 K) K (gen l i) = algebraMap (𝓞 K) K (gen l j) * y ^ l) : i = j := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨b, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsK : algebraMap (𝓞 K) K s ≠ 0 := by simpa using hs0
  have he : gen l i * s ^ l = gen l j * b ^ l := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    simp only [map_mul, map_pow, hy, div_pow]
    field_simp
  have w055743 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne', mul_zero] at he
    exact mul_ne_zero (w669664 l i) (pow_ne_zero l hs0) he
  have w462571 : ((rep i.1 : Ideal (𝓞 K)) * Ideal.span {s}) ^ l =
      ((rep j.1 : Ideal (𝓞 K)) * Ideal.span {b}) ^ l := by
    rw [mul_pow, mul_pow, w165772, w165772, Ideal.span_singleton_pow,
      Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, he]
  have heq : (rep i.1 : Ideal (𝓞 K)) * Ideal.span {s} = (rep j.1 : Ideal (𝓞 K)) * Ideal.span {b} :=
    dvd_antisymm ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hl.ne').mp w462571.dvd)
        ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hl.ne').mp w462571.symm.dvd)
  have hc : ClassGroup.mk0 (rep i.1) = ClassGroup.mk0 (rep j.1) :=
    ClassGroup.mk0_eq_mk0_iff.mpr ⟨s, b, hs0, w055743, by rw [mul_comm, heq, mul_comm]⟩
  rw [w172956, w172956] at hc
  exact Subtype.ext hc

end w403962.w290609.v555161.w045889
