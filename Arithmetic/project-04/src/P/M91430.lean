module
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

open scoped NumberField

open Module UniqueFactorizationMonoid

variable {K : Type*} [Field K] [NumberField K]

private lemma w987172 {q : Ideal (𝓞 K)} [q.IsPrime] (hq : q ≠ ⊥) {l : ℕ}
    (hl : l.Prime) (h : l ∣ Ideal.absNorm q) : (l : 𝓞 K) ∈ q := by
  have : NeZero q := ⟨hq⟩
  have hr := Nat.absNorm_under_prime q
  rw [← Ideal.pow_inertiaDeg (Ideal.absNorm (Ideal.under ℤ q)) q] at h
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hr).mp (hl.dvd_of_dvd_pow h)
  exact Int.absNorm_under_mem q

private lemma w414671 {l : ℕ} [Fact l.Prime] (s : Multiset ℕ) (hs : 0 ∉ s) :
    padicValNat l s.prod = (s.map (padicValNat l)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.mem_cons, not_or] at hs
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      padicValNat.mul (Ne.symm hs.1) (Multiset.prod_ne_zero hs.2), ih hs.2]

theorem w035563 {x : 𝓞 K} (hx : x ≠ 0) {l : ℕ} (hl : l.Prime) :
    padicValNat l (Algebra.norm ℤ x).natAbs =
      ∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(l : 𝓞 K)})).toFinset,
        padicValNat l (Ideal.absNorm q) * multiplicity q (Ideal.span {x}) := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  have hI : Ideal.span {x} ≠ ⊥ := by simpa using hx
  have hL : Ideal.span {(l : 𝓞 K)} ≠ ⊥ := by simpa using hl.ne_zero
  set S := normalizedFactors (Ideal.span {x}) with hS
  set T := (normalizedFactors (Ideal.span {(l : 𝓞 K)})).toFinset with hT
  have hS0 : 0 ∉ S.map Ideal.absNorm := by
    rw [Multiset.mem_map]
    rintro ⟨q, hq, h0⟩
    exact ne_zero_of_mem_normalizedFactors hq (Ideal.absNorm_eq_zero_iff.mp h0)
  have hN : (Algebra.norm ℤ x).natAbs = (S.map Ideal.absNorm).prod := by
    rw [← Ideal.absNorm_span_singleton, ← map_multiset_prod, hS,
      Ideal.prod_normalizedFactors_eq_self hI]
  rw [hN, w414671 _ hS0, Multiset.map_map, Finset.sum_multiset_map_count]
  have hR : ∀ q ∈ T, padicValNat l (Ideal.absNorm q) * multiplicity q (Ideal.span {x}) =
      padicValNat l (Ideal.absNorm q) * S.count q := by
    intro q hq
    rw [multiplicity_eq_count_normalizedFactors
      (irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp hq)) hI, normalize_eq]
  rw [Finset.sum_congr rfl hR,
    Finset.sum_subset (Finset.subset_union_left (s₂ := T)), 
    Finset.sum_subset (Finset.subset_union_right (s₁ := S.toFinset) (s₂ := T))]
  · exact Finset.sum_congr rfl fun q _ => by simp [mul_comm]
  · intro q hq w679150
    have w569101 : q ∈ S := by
      simpa [w679150] using (Finset.mem_union.mp hq)
    have hprime : q.IsPrime := (Ideal.mem_normalizedFactors_iff hI).mp w569101 |>.1
    have w190203 : q ≠ ⊥ := ne_zero_of_mem_normalizedFactors w569101
    have hnd : ¬ l ∣ Ideal.absNorm q := by
      intro hd
      apply w679150
      rw [hT, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hL]
      exact ⟨hprime, (Ideal.span_singleton_le_iff_mem _).mpr
        (w987172 w190203 hl hd)⟩
    simp [padicValNat.eq_zero_of_not_dvd hnd]
  · intro q _ w569101
    simp [Multiset.count_eq_zero.mpr (fun h => w569101 (Multiset.mem_toFinset.mpr h))]

theorem w609663 {l : ℕ} (hl : l.Prime) :
    ∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(l : 𝓞 K)})).toFinset,
      multiplicity q (Ideal.span {(l : 𝓞 K)}) * padicValNat l (Ideal.absNorm q) = finrank ℚ K := by
  have : Fact l.Prime := ⟨hl⟩
  have h := w035563 (K := K) (x := (l : 𝓞 K)) (by exact_mod_cast hl.ne_zero) hl
  rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_span_natCast,
    NumberField.RingOfIntegers.rank, padicValNat.prime_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
