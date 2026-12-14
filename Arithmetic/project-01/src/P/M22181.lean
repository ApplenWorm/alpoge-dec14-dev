module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open w439130.w611278.Dual MvPolynomial

namespace w992112

variable [Algebra w687479 ℂ]

theorem w785329 (σ : ℂ ≃+* ℂ) (x : w687479) :
    ∃ c : w687479, algebraMap w687479 ℂ c = σ (algebraMap w687479 ℂ x) := by
  set z := σ (algebraMap w687479 ℂ x)
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hz : IsIntegral w687479 z :=
    ((hx.map (IsScalarTower.toAlgHom ℚ w687479 ℂ)).map σ.toRingHom.toRatAlgHom).tower_top
  have hq : (minpoly w687479 z).leadingCoeff = 1 := minpoly.monic hz
  have h : (minpoly w687479 z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible w687479 (minpoly.irreducible hz)
  have hr : Polynomial.aeval z (minpoly w687479 z) = 0 := minpoly.aeval w687479 z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hr
  exact ⟨-(minpoly w687479 z).coeff 0, by rw [map_neg]; exact hr.symm⟩

end w992112

public theorem v965794 : w616018 := by
  intro _ L m J I R _ _ _ θ θ' T τ hd hT hτ
  classical
  choose c hc using fun (r : R) (j : J) => w992112.w785329 (τ r) (θ j)
  choose c' hc' using fun (r : R) (j : J) => w992112.w785329 (τ r) (θ' j)
  have w637352 : ∀ r r', ∑ j, c r j * c' r' j = if r = r' then 1 else 0 := by
    intro r r'
    apply (algebraMap w687479 ℂ).injective
    have hsum : algebraMap w687479 ℂ (∑ j, c r j * c' r' j) = τ r' (∑ j, ((τ r')⁻¹ * τ r)
        (algebraMap w687479 ℂ (θ j)) * algebraMap w687479 ℂ (θ' j)) := by
      simp only [map_sum, map_mul, hc, hc', RingAut.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply]
    rw [hsum]
    split_ifs with h
    · subst h
      rw [inv_mul_cancel]
      simp only [RingAut.one_apply, ← map_mul, ← map_sum, hd.one, map_one]
    · rw [hd.zero _ fun hf => h (hτ r r' hf), map_zero, map_zero]
  let Y : R × I → MvPolynomial (I × J) w687479 := fun a => ∑ j, C (c a.1 j) * X (a.2, j)
  let ψ : MvPolynomial (I × J) w687479 →ₐ[w687479] MvPolynomial (R × I) w687479 :=
    aeval fun b => ∑ r, C (c' r b.2) * X (r, b.1)
  have hleft : ψ.comp (aeval Y) = AlgHom.id w687479 _ := by
    refine algHom_ext fun a => ?_
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, Y, ψ, map_sum, map_mul, aeval_C,
      algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, w637352]
    simp
  have hY : AlgebraicIndependent w687479 Y := algebraicIndependent_iff_injective_aeval.mpr
    (Function.LeftInverse.injective (g := ψ) fun p => DFunLike.congr_fun hleft p)
  have w428092 := hY.map' (algebraicIndependent_iff_injective_aeval.mp hT)
  convert w428092 using 1
  ext a
  simp [Y, map_sum, hc]

end w439130.w611278.v274497
