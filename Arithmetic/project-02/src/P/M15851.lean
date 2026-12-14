import P.M36082
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section

open Polynomial

namespace w439130.w733592.w446083

theorem w153739 {R : Type} [CommRing R] [IsDomain R] (p : (FractionRing R)[X]) :
    ∃ c : R, c ≠ 0 ∧ ∃ q : R[X], q.map (algebraMap R (FractionRing R)) =
      C (algebraMap R (FractionRing R) c) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors R) p, ?_⟩
  rw [h, Algebra.smul_def, Polynomial.algebraMap_apply]

theorem w681734 {R : Type} [CommRing R] [IsDomain R] (P Q : Polynomial R) (hQ : Q ≠ 0) :
    ∃ (f g u v : Polynomial R) (ρ : R), ρ ≠ 0 ∧ g ≠ 0 ∧ u * f + v * g = Polynomial.C ρ ∧ f * Q = g * P := by
  classical
  let φ := algebraMap R (FractionRing R)
  have hinj : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have w942979 : Function.Injective (Polynomial.map φ) := Polynomial.map_injective φ hinj
  set P' := P.map φ with hP'
  set Q' := Q.map φ with w233936
  have hQ' : Q' ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hQ
  set G := GCDMonoid.gcd P' Q'
  have hG : G ≠ 0 := gcd_ne_zero_of_right hQ'
  set P₁ := P' / G
  set Q₁ := Q' / G
  have hP : G * P₁ = P' := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_left _ _)
  have hQq : G * Q₁ = Q' := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_right _ _)
  have hQ₁ : Q₁ ≠ 0 := by rintro h; rw [h, mul_zero] at hQq; exact hQ' hQq.symm
  obtain ⟨a, b, hab⟩ := isCoprime_div_gcd_div_gcd (p := P') hQ'
  replace hab : a * P₁ + b * Q₁ = 1 := hab
  clear_value P₁ Q₁ G P' Q'
  obtain ⟨c₁, hc₁, f₀, hf₀⟩ := w153739 P₁
  obtain ⟨c₂, hc₂, g₀, hg₀⟩ := w153739 Q₁
  obtain ⟨c₃, hc₃, u₀, w407711⟩ := w153739 a
  obtain ⟨c₄, hc₄, v₀, hv₀⟩ := w153739 b
  replace hf₀ : f₀.map φ = C (φ c₁) * P₁ := hf₀
  replace hg₀ : g₀.map φ = C (φ c₂) * Q₁ := hg₀
  replace w407711 : u₀.map φ = C (φ c₃) * a := w407711
  replace hv₀ : v₀.map φ = C (φ c₄) * b := hv₀
  refine ⟨C c₂ * f₀, C c₁ * g₀, C c₄ * u₀, C c₃ * v₀, c₁ * c₂ * c₃ * c₄, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃) hc₄
  · refine mul_ne_zero (C_ne_zero.2 hc₁) ?_
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hg₀
    exact hg₀.elim (fun h => hc₂ (hinj (h.trans φ.map_zero.symm))) hQ₁
  · apply w942979
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hf₀, hg₀, w407711, hv₀,
      map_mul]
    linear_combination (C (φ c₁) * C (φ c₂) * C (φ c₃) * C (φ c₄)) * hab
  · apply w942979
    simp only [Polynomial.map_mul, Polynomial.map_C, hf₀, hg₀]
    rw [← hP', ← w233936]
    linear_combination (C (φ c₁) * C (φ c₂)) * (Q₁ * hP - P₁ * hQq)

end w439130.w733592.w446083
