module
public import P.M38405
import P.M99019
import Mathlib.Data.Int.WithZero
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
namespace w439130.w611278.Dual.w541035
open NumberField IsDedekindDomain
open scoped NNReal

section Values
variable {K : Type} [Field K] (u : Valuation K ℝ≥0)

theorem w985936 (n : ℕ) : u (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact Valuation.map_add_le _ ih (by simp)

theorem w573633 (z : ℤ) : u (z : K) ≤ 1 := by
  rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩ <;> simp [w985936]

theorem w562537 (n : ℕ) (w143865 : n ≠ 0) (hn : u (n : K) < 1) : ∃ q : ℕ, q.Prime ∧ u (q : K) < 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at hn
    have hq := Nat.minFac_prime hn1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    by_cases hqv : u (n.minFac : K) < 1
    · exact ⟨_, hq, hqv⟩
    · have w094685 : u (n.minFac : K) = 1 := le_antisymm (w985936 u _) (not_lt.1 hqv)
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hm
        exact w143865 hm
      have w930122 : m < n := by
        have := hq.two_le
        rw [hm]
        nlinarith [Nat.pos_of_ne_zero hm0]
      refine ih m w930122 hm0 ?_
      rw [hm, Nat.cast_mul, map_mul, w094685, one_mul] at hn
      exact hn

theorem w794822 {y : K} (hy : IsIntegral ℤ y) : u y ≤ 1 := by
  obtain ⟨P, w295639, hP⟩ := hy
  by_contra hlt
  push_neg at hlt
  have hy0 : u y ≠ 0 := (lt_trans zero_lt_one hlt).ne'
  have hsum : u (∑ i ∈ Finset.range P.natDegree, (P.coeff i : K) * y ^ i) < u y ^ P.natDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hy0) fun i hi => ?_
    rw [map_mul, map_pow]
    calc u (P.coeff i : K) * u y ^ i ≤ 1 * u y ^ i := mul_le_mul_of_nonneg_right (w573633 u _) (by simp)
      _ = u y ^ i := one_mul _
      _ < u y ^ P.natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  have h0 : y ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, (P.coeff i : K) * y ^ i = 0 := by
    have := hP
    rw [← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
      w295639.coeff_natDegree, one_smul, add_comm] at this
    simpa [zsmul_eq_mul] using this
  rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg, map_pow] at hsum
  exact lt_irrefl _ hsum

end Values

theorem w973288 {L X : Type} [Field L] [CharZero L] [Field X] [CharZero X]
    [Algebra.IsAlgebraic ℚ X] (φ : L →+* X) : @Algebra.IsAlgebraic L X _ _ φ.toAlgebra := by
  letI := φ.toAlgebra
  haveI : IsScalarTower ℚ L X := IsScalarTower.of_algebraMap_eq fun q => by
    simp [RingHom.algebraMap_toAlgebra]
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

end w439130.w611278.Dual.w541035

namespace w439130.w611278.Dual
open NumberField IsDedekindDomain w541035
open scoped NNReal

public theorem w010464 : w104235 := by
  intro w601425 L _ _ a
  letI : Algebra L w687479 := a.toAlgebra
  haveI : Algebra.IsAlgebraic L w687479 := w973288 a
  refine ⟨fun w => ?_, fun s => ?_, fun σ => ?_, fun L' _ _ b => ?_⟩
  ·
    have he : (1 : ℝ≥0) < 2 := one_lt_two
    let f := WithZeroMulInt.toNNReal (ne_zero_of_lt he)
    have hf : StrictMono f := WithZeroMulInt.toNNReal_strictMono he
    let u : Valuation L ℝ≥0 := Valuation.map f hf.monotone (w.valuation L)
    obtain ⟨v, w573381⟩ := w601425 L w687479 u
    have hva : ∀ c, v (a c) = f (w.valuation L c) := fun c => w573381 c
    have w448920 : ∀ c, v (a c) ≤ 1 ↔ w.valuation L c ≤ 1 := fun c => by
      rw [hva, ← map_one f, hf.le_iff_le]
    have w143865 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have w653346 : w.valuation L (Ideal.absNorm w.asIdeal : L) < 1 := by
      have h := (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)
      simpa using h
    have w867565 : v (Ideal.absNorm w.asIdeal : w687479) < 1 := by
      rw [← map_natCast a, hva, ← map_one f]
      exact hf w653346
    obtain ⟨q, hq, hqv⟩ := w562537 v _ w143865 w867565
    exact ⟨⟨v, q, hq, hqv⟩, w448920⟩
  ·
    have hint : ∀ r : 𝓞 L, s.v (a r) ≤ 1 := fun r =>
      w794822 s.v ((NumberField.RingOfIntegers.isIntegral_coe r).map (Algebra.ofId L w687479))
    let P : Ideal (𝓞 L) :=
      { carrier := {r | s.v (a r) < 1}
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          show s.v (a ((x + y : 𝓞 L) : L)) < 1
          push_cast
          rw [map_add]
          exact Valuation.map_add_lt _ hx hy
        smul_mem' := fun c x hx => by
          show s.v (a ((c * x : 𝓞 L) : L)) < 1
          push_cast
          rw [map_mul, map_mul]
          exact mul_lt_one_of_nonneg_of_lt_one_right (hint c) (by simp) hx }
    have hprime : P.IsPrime := by
      refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
      · have h1 : (1 : 𝓞 L) ∈ P := h ▸ Submodule.mem_top
        have : s.v (a ((1 : 𝓞 L) : L)) < 1 := h1
        simp at this
      · have h2 : s.v (a ((x * y : 𝓞 L) : L)) < 1 := hxy
        push_cast at h2
        rw [map_mul, map_mul] at h2
        by_contra w713276
        push_neg at w713276
        have hx1 : s.v (a x) = 1 := le_antisymm (hint x) (not_lt.1 fun h => w713276.1 h)
        have hy1 : s.v (a y) = 1 := le_antisymm (hint y) (not_lt.1 fun h => w713276.2 h)
        rw [hx1, hy1, one_mul] at h2
        exact lt_irrefl _ h2
    have hbot : P ≠ ⊥ := by
      intro h
      have hp : ((s.p : 𝓞 L)) ∈ P := by
        show s.v (a ((s.p : 𝓞 L) : L)) < 1
        push_cast
        rw [map_natCast]
        exact s.lt
      rw [h, Ideal.mem_bot] at hp
      exact s.prime.ne_zero (by exact_mod_cast hp)
    let w : HeightOneSpectrum (𝓞 L) := ⟨P, hprime, hbot⟩
    refine ⟨w, fun c => ?_⟩
    have key := w439130.w611278.w681870.w398652.w968185 L w (s.v.comap a).valuationSubring
      (fun r => hint r) (fun r hr x hx h => by
        have hx' : s.v (a x) ≤ 1 := hx
        have hr' : s.v (a r) < 1 := hr
        have := congrArg (fun z => s.v (a z)) h
        simp only [map_mul, map_one] at this
        have hlt := mul_lt_one_of_nonneg_of_lt_one_left (by simp) hr' hx'
        rw [this] at hlt
        exact lt_irrefl _ hlt) c
    exact key
  ·
    letI : Algebra L ℂ := σ.toAlgebra
    let τ : w687479 →ₐ[L] ℂ := IsAlgClosed.lift
    exact ⟨τ.toRingHom, RingHom.ext fun x => τ.commutes x⟩
  ·
    letI : Algebra L L' := b.toAlgebra
    haveI : Algebra.IsAlgebraic L L' := w973288 b
    let a' : L' →ₐ[L] w687479 := IsAlgClosed.lift
    exact ⟨a'.toRingHom, RingHom.ext fun x => a'.commutes x⟩

end w439130.w611278.Dual
