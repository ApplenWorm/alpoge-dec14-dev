module
public import P.M88718

@[expose] public section

noncomputable section

namespace w439130.v648205.w626428
namespace v384566.w340436

open MvPolynomial
open scoped Polynomial

section Field

variable {K : Type*} [Field K]

theorem v713420 (F : MvPolynomial (Fin 2) K) (p q c : K[X]) :
    aeval ![p.comp c, q.comp c] F = (aeval ![p, q] F).comp c := by
  rw [show ((aeval ![p, q]) F).comp c = Polynomial.aeval c (aeval ![p, q] F) from rfl,
    ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun g => aeval g F) (funext fun i => ?_)
  fin_cases i <;> rfl

theorem w018172 {f c : K[X]} (hc : 0 < c.natDegree) (h : f.comp c = 0) : f = 0 := by
  rcases Polynomial.comp_eq_zero_iff.mp h with h | ⟨-, h⟩
  · exact h
  · have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_C] at this
    omega

end Field

def w475112 (w : ℚ[X]) (A B : w260135) : w260135 :=
  ∑ i ∈ Finset.range (w.natDegree + 1), C (w.coeff i) * A ^ i * B ^ (w.natDegree - i)

theorem w907348 {S : Type*} [CommRing S] [Algebra ℚ S] (f : w260135 →ₐ[ℚ] S) (w : ℚ[X]) (A B : w260135)
    (s : S) (h : f A = s * f B) : f (w475112 w A B) = f B ^ w.natDegree * Polynomial.aeval s w := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [w475112, map_sum, map_mul, map_pow, MvPolynomial.algHom_C, h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def]
  conv_rhs => rw [← pow_mul_pow_sub (f B) hi']
  ring

theorem w876982 (w : ℚ[X]) (hw : 0 < w.natDegree) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ (τ : ℚ) (m : ℤ), w.eval τ = m → ∃ t : ℤ, (t : ℚ) = a * τ := by
  classical
  obtain ⟨b, hb, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) w
  set P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) w
  have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have w795580 : P.natDegree = w.natDegree := by
    have := congrArg Polynomial.natDegree hP
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
      Polynomial.natDegree_smul _ w055743] at this
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at w795580; omega
  refine ⟨(P.leadingCoeff : ℚ), by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP0, ?_⟩
  intro τ m hτ
  have w432456 : Polynomial.aeval τ (P - Polynomial.C (b * m)) = 0 := by
    have h1 : Polynomial.aeval τ P = b * m := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hP, Polynomial.eval_smul, hτ]
      simp
    rw [map_sub, h1, Polynomial.aeval_C]
    simp
  have hlc : (P - Polynomial.C (b * m)).leadingCoeff = P.leadingCoeff := by
    apply Polynomial.leadingCoeff_sub_of_degree_lt
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_eq_natDegree hP0]
    exact_mod_cast (w795580 ▸ hw)
  obtain ⟨k, hk⟩ := hlc ▸ den_dvd_of_is_root w432456
  refine ⟨IsFractionRing.num ℤ τ * k, ?_⟩
  have hd : ((IsFractionRing.den ℤ τ : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero (IsFractionRing.den ℤ τ).2
  have w394062 : (IsFractionRing.num ℤ τ : ℚ) = ((IsFractionRing.den ℤ τ : ℤ) : ℚ) * τ := by
    have := IsFractionRing.mk'_num_den' ℤ τ
    simp only [algebraMap_int_eq, eq_intCast] at this
    rw [div_eq_iff hd] at this
    linarith
  rw [hk]
  push_cast
  rw [w394062]
  ring

end v384566.w340436

end w439130.v648205.w626428
