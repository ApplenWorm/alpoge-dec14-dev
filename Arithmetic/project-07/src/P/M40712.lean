module
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem w430374 {q : Ideal (𝓞 K)} [q.IsMaximal] {l : ℕ} (hl : l.Prime)
    (hlq : (l : 𝓞 K) ∈ q) {j : ℕ} {m : ℤ} (hm : q ^ j ∣ Ideal.span {(m : 𝓞 K)}) :
    (l : ℤ) ^ ((j + multiplicity q (Ideal.span {(l : 𝓞 K)}) - 1) /
      multiplicity q (Ideal.span {(l : 𝓞 K)})) ∣ m := by
  set e := multiplicity q (Ideal.span {(l : 𝓞 K)}) with he
  rcases Nat.eq_zero_or_pos e with he0 | w022898
  · simp [he0]
  have hfin : FiniteMultiplicity q (Ideal.span {(l : 𝓞 K)}) := by
    by_contra h
    exact w022898.ne' (multiplicity_eq_zero_of_not_finiteMultiplicity h)
  rcases eq_or_ne m 0 with rfl | hm0
  · exact dvd_zero _
  have w924282 : FiniteMultiplicity (l : ℤ) m :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hl.ne_one, hm0⟩
  obtain ⟨u, w952903, hu⟩ := w924282.exists_eq_pow_mul_and_not_dvd
  generalize multiplicity (l : ℤ) m = c at w952903
  subst w952903
  have w308160 : (l : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have w041218 : q ≠ ⊥ := fun h ↦ w308160 (by simpa [h] using hlq)
  have hqp : Prime q := Ideal.prime_of_isPrime w041218 inferInstance
  have hcop : IsCoprime (l : ℤ) u :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hl)).coprime_iff_not_dvd.mpr hu
  have w708448 : (u : 𝓞 K) ∉ q := by
    intro w708448
    obtain ⟨a, b, hab⟩ := hcop
    apply Ideal.IsMaximal.ne_top ‹q.IsMaximal›
    rw [Ideal.eq_top_iff_one]
    have h1 : ((a * l + b * u : ℤ) : 𝓞 K) = 1 := by rw [hab]; simp
    rw [← h1]
    push_cast
    exact q.add_mem (q.mul_mem_left _ hlq) (q.mul_mem_left _ w708448)
  have w477261 : Ideal.span {((l ^ c * u : ℤ) : 𝓞 K)} =
      Ideal.span {(l : 𝓞 K)} ^ c * Ideal.span {(u : 𝓞 K)} := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
    push_cast
    rfl
  have hmul : emultiplicity q (Ideal.span {((l ^ c * u : ℤ) : 𝓞 K)}) = c * e := by
    rw [w477261, emultiplicity_mul hqp, emultiplicity_pow hqp, hfin.emultiplicity_eq_multiplicity,
      emultiplicity_eq_zero.mpr (by rwa [Ideal.dvd_span_singleton]), add_zero]
  have hj : j ≤ c * e := by
    have h := pow_dvd_iff_le_emultiplicity.mp hm
    rw [hmul] at h
    exact_mod_cast h
  have hk : (j + e - 1) / e ≤ c := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul w022898, Nat.succ_mul]
    generalize c * e = t at hj ⊢
    omega
  exact (pow_dvd_pow _ hk).mul_right _
