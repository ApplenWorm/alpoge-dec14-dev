module
public import P.M39284

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.w233111
open MvPolynomial

namespace w681319

theorem w881683 {R K : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {ϑ : K} {p b : Polynomial R} (hp : Irreducible p)
    (hp0 : 0 < p.natDegree) (w898904 : p.eval₂ f ϑ = 0) (hb : b ≠ 0) (w640696 : b.eval₂ f ϑ = 0) :
    p.natDegree ≤ b.natDegree := by
  let : Algebra (FractionRing R) K := (IsFractionRing.lift hf).toAlgebra
  have hcomp : ∀ q : Polynomial R,
      Polynomial.aeval ϑ (q.map (algebraMap R (FractionRing R))) = q.eval₂ f ϑ := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hirr : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    ((hp.isPrimitive hp0.ne').irreducible_iff_irreducible_map_fraction_map).1 hp
  have w159613 := minpoly.eq_of_irreducible hirr (by rw [hcomp]; exact w898904)
  have hb' : b.map (algebraMap R (FractionRing R)) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero (FractionRing R) ϑ hb' (by rw [hcomp]; exact w640696)
  have hlc : (p.map (algebraMap R (FractionRing R))).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  rw [← w159613, Polynomial.degree_mul_C hlc] at hle
  have := Polynomial.natDegree_le_natDegree hle
  rwa [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj] at this

theorem w809890 {A K : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Field K] (φ : A →+* K) {W : A} (hW : W ≠ 0) (hφ : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW
  have hu' : φ (UniqueFactorizationMonoid.factors W).prod = 0 := by
    rw [← hu, map_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu'
  obtain ⟨V, hV, hV0⟩ := hu'
  exact ⟨V, UniqueFactorizationMonoid.irreducible_of_factor V hV,
    UniqueFactorizationMonoid.dvd_of_mem_factors hV, hV0⟩

theorem w468602 {s : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] (ϑ : K) (t : Fin s → K)
    (V : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) V).eval₂ (aeval t).toRingHom ϑ = aeval (fun o : Option (Fin s) => o.elim ϑ t) V := by
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom ϑ).comp
      (optionEquivLeft F (Fin s)).toRingEquiv.toRingHom = (aeval (fun o : Option (Fin s) => o.elim ϑ t)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin s)) F →+* K => g V) key

end w681319

open w681319 in
theorem w711272 : w681319 := by
  intro s F K _ _ _ W ϑ t hW ht w074644
  set φ := aeval (R := F) (fun o : Option (Fin s) => o.elim ϑ t) with hφ
  obtain ⟨V₀, w675621, w252441, w846249⟩ := w809890 φ.toRingHom hW w074644
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 w675621.ne_zero
  set V := C (V₀.coeff α)⁻¹ * V₀ with w885043
  have hunit : IsUnit (C (V₀.coeff α)⁻¹ : MvPolynomial (Option (Fin s)) F) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hα)).map C
  have hirr : Irreducible V := (irreducible_isUnit_mul hunit).2 w675621
  have w993341 : φ V = 0 := by
    rw [w885043, map_mul]
    exact mul_eq_zero_of_right _ w846249
  have hinj : Function.Injective (aeval (R := F) t) := ht
  set p := optionEquivLeft F (Fin s) V with hp
  have hpdeg : p.natDegree = V.degreeOf none := natDegree_optionEquivLeft F V
  have w898904 : p.eval₂ (aeval t).toRingHom ϑ = 0 := by rw [hp, w468602]; exact w993341
  have w184845 : Irreducible p := (MulEquiv.irreducible_iff (optionEquivLeft F (Fin s)).toMulEquiv).2 hirr
  have hpos : 0 < V.degreeOf none := by
    rw [← hpdeg, Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at w898904
    have hc : p.coeff 0 = 0 := hinj (by simpa using w898904)
    have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact w184845.ne_zero this
  refine ⟨V, ?_, ⟨α, ?_⟩, w993341, hpos, fun b w303083 w640696 => ?_⟩
  · refine dvd_trans ⟨C (V₀.coeff α), ?_⟩ w252441
    rw [w885043, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
  · rw [w885043, coeff_C_mul, inv_mul_cancel₀ hα]
  · by_contra hb
    have := w881683 (aeval t).toRingHom hinj w184845 (hpdeg ▸ hpos) w898904 hb w640696
    omega

end w439130.v262029.w988133.w233111
