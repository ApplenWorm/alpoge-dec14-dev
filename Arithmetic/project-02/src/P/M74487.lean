import P.M12990

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w610061 (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] :
    ∃ ι : R →+* ℂ, Function.Injective ι := by
  let L := AlgebraicClosure (FractionRing (MvPolynomial ℂ R))
  have hinj : Function.Injective (algebraMap (FractionRing (MvPolynomial ℂ R)) L) := RingHom.injective _
  have hP : Cardinal.mk (FractionRing (MvPolynomial ℂ R)) = Cardinal.mk ℂ := by
    rw [IsFractionRing.cardinalMk (MvPolynomial ℂ R), MvPolynomial.cardinalMk_eq_max,
      max_eq_left (le_max_of_le_right (Cardinal.aleph0_le_mk ℂ)),
      max_eq_right (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk ℂ))]
  have hL : Cardinal.mk L = Cardinal.mk ℂ := by
    refine le_antisymm ?_ (hP ▸ Cardinal.mk_le_of_injective hinj)
    refine (Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing (MvPolynomial ℂ R)) L).trans ?_
    rw [hP, max_eq_left (Cardinal.aleph0_le_mk ℂ)]
  have hι : Function.Injective ((algebraMap (FractionRing (MvPolynomial ℂ R)) L).comp
      ((algebraMap (MvPolynomial ℂ R) (FractionRing (MvPolynomial ℂ R))).comp MvPolynomial.C)) :=
    hinj.comp ((IsFractionRing.injective (MvPolynomial ℂ R) _).comp (MvPolynomial.C_injective ℂ R))
  have : CharZero L := (RingHom.charZero_iff hι).1 inferInstance
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ)
    (by rw [hL, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) (Cardinal.eq.1 hL)
  exact ⟨e.toRingHom.comp _, e.injective.comp hι⟩

theorem w710509 {k : ℕ} {Q : MvPolynomial (Fin k) ℂ} (hQ : Q ≠ 0) :
    ∃ a : Fin k → ℤ, MvPolynomial.eval (fun j => (a j : ℂ)) Q ≠ 0 := by
  by_contra h
  push Not at h
  refine hQ (MvPolynomial.funext_set (fun _ => range (Int.cast : ℤ → ℂ))
    (fun _ => infinite_range_of_injective Int.cast_injective) fun x hx => ?_)
  choose a ha using fun j => hx j trivial
  rw [map_zero, ← h a, funext ha]

theorem w307017 {R : Type} [CommRing R] (D : R[X]) (d : ℕ) : ∃ h : R,
    ∀ (ρ : R →+* ℂ) (c : ℂ) (p : ℂ[X]), c ≠ 0 → p.Monic → p.natDegree = d → D.map ρ = C c * p →
      (p.Separable ↔ ρ h ≠ 0) := by
  refine ⟨resultant D (derivative D) d (d - 1), fun ρ c p hc hp hpd hD => ?_⟩
  rw [← resultant_map_map, ← derivative_map, hD, derivative_C_mul, resultant_C_mul_left, resultant_C_mul_right,
    separable_def, ← isUnit_resultant_iff_isCoprime hp, isUnit_iff_ne_zero, natDegree_derivative, hpd]
  simp [hc]

theorem w939556 {g k : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (C : w569116 R g) (ρ : R →+* R') (a : Fin k → R) :
    shift (C.map ρ) k (fun j => ρ (a j)) = (shift C k a).map ρ := by
  ext n
  simp [shift, w569116.map, HahnSeries.coeff_sum]

end w439130.w705092.w742786
