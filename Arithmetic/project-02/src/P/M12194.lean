module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w250134

open MvPolynomial

open Polynomial in
private theorem w096408 {F K : Type} [Field F] [Field K] {f : F[X] →+* K}
    (hf : Function.Injective f) {y : K} {G u : F[X][X]} (hG : Irreducible G) (w736210 : G.eval₂ f y = 0)
    (hu : u.eval₂ f y = 0) : G ∣ u := by
  let : Algebra (FractionRing F[X]) K := (IsFractionRing.lift hf).toAlgebra
  have w000881 : ∀ p : F[X][X], aeval y (p.map (algebraMap F[X] (FractionRing F[X]))) = p.eval₂ f y := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext fun a => IsFractionRing.lift_algebraMap hf a
  have w795580 : G.natDegree ≠ 0 := by
    intro h
    rw [eq_C_of_natDegree_eq_zero h, Polynomial.eval₂_C] at w736210
    have h1 : G.coeff 0 = 0 := hf (by rw [w736210, map_zero])
    exact hG.ne_zero (by rw [eq_C_of_natDegree_eq_zero h, h1, map_zero])
  have hprim : G.IsPrimitive := hG.isPrimitive w795580
  have hirr : Irreducible (G.map (algebraMap F[X] (FractionRing F[X]))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).mp hG
  have w432456 : aeval y (G.map (algebraMap F[X] (FractionRing F[X]))) = 0 := by rw [w000881, w736210]
  have hint : IsIntegral (FractionRing F[X]) y := (show IsAlgebraic (FractionRing F[X]) y from
    ⟨_, hirr.ne_zero, w432456⟩).isIntegral
  have h1 := (minpoly.irreducible hint).dvd_symm hirr (minpoly.dvd _ _ w432456)
  have h2 := minpoly.dvd (FractionRing F[X]) y
    (p := u.map (algebraMap F[X] (FractionRing F[X]))) (by rw [w000881, hu])
  exact hprim.dvd_of_fraction_map_dvd_fraction_map (h1.trans h2)

private theorem w639511 {F K : Type} [Field F] [Field K] [Algebra F K]
    {z : Fin 2 → K} (hz : Transcendental F (z 0)) {G u : MvPolynomial (Fin 2) F} (hG : Irreducible G)
    (h0 : aeval z G = 0) (hu : aeval z u = 0) : G ∣ u := by
  let e := Polynomial.Bivariate.equivMvPolynomial F
  have hφ : (aeval z : MvPolynomial (Fin 2) F →ₐ[F] K).toRingHom.comp e.toRingEquiv.toRingHom =
      Polynomial.eval₂RingHom (Polynomial.aeval (z 0) : Polynomial F →ₐ[F] K).toRingHom (z 1) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext a
      simp [e]
    · simp [e]
    · simp [e]
  have w000881 : ∀ p, aeval z (e p) =
      Polynomial.eval₂ (Polynomial.aeval (z 0) : Polynomial F →ₐ[F] K).toRingHom (z 1) p := by
    intro p
    exact congrArg (fun φ => φ p) hφ
  have hinj : Function.Injective (Polynomial.aeval (z 0) : Polynomial F →ₐ[F] K).toRingHom :=
    transcendental_iff_injective.mp hz
  have hG' : Irreducible (e.symm G) := (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hG
  have hd := w096408 hinj hG' (y := z 1) (u := e.symm u)
    ((w000881 _).symm.trans (by rw [e.apply_symm_apply]; exact h0))
    ((w000881 _).symm.trans (by rw [e.apply_symm_apply]; exact hu))
  simpa using map_dvd e hd

theorem w580320 {F K : Type} [Field F] [Field K] [Algebra F K] {z : Fin 2 → K}
    (hz : ∃ i, Transcendental F (z i)) {G : MvPolynomial (Fin 2) F} (hG : Irreducible G) (h0 : aeval z G = 0) :
    RingHom.ker (aeval z : MvPolynomial (Fin 2) F →ₐ[F] K) = Ideal.span {G} := by
  refine le_antisymm (fun u hu => ?_) (Ideal.span_le.mpr (by simpa using h0))
  rw [RingHom.mem_ker] at hu
  rw [Ideal.mem_span_singleton]
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  · exact w639511 hi hG h0 hu
  · let σ := Equiv.swap (0 : Fin 2) 1
    have hσ : ∀ p : MvPolynomial (Fin 2) F, rename σ (rename σ p) = p := fun p => by
      rw [rename_rename]; convert rename_id_apply p; ext j; simp [σ]
    have hz' : ∀ p : MvPolynomial (Fin 2) F, aeval (z ∘ σ) (rename σ p) = aeval z p := fun p => by
      rw [aeval_rename]; congr 1; ext j; simp [σ]
    have hG' : Irreducible (rename σ G) :=
      (MulEquiv.irreducible_iff (renameEquiv F σ).toMulEquiv).mpr hG
    have hd := w639511 (z := z ∘ σ) (by simpa [σ] using hi) hG'
      (by rw [hz', h0]) (by rw [hz', hu])
    simpa [hσ] using map_dvd (rename σ) hd

end w439130.w250134
