import P.M43338
import P.M11848

namespace w439130.D
open NumberField Polynomial w357961
open w357961.w080701 (w702044)

def w639034 (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem w366945 {R S ι : Type} [CommSemiring R] [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

theorem w977590.w096168 {R K : Type} [CommRing R] [Field K] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w977590 a N G) (φ : R →+* K) : w042895 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

theorem w050614 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (w702044 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    w200149 σ G = G.map (MvPolynomial.map (w933866.comp σ)) := by
  rw [w200149, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem w282402 {cg ci : ℕ → ℕ → ℕ → ℕ} (hg : w827923 cg) (hi : w011742 ci) :
    w882393 (w639034 cg ci) := by
  intro a N d F _ _ hd w452882 α₁ β₁ w359168 Λ hΛ w736285 w166841 w254759 w344235 w811571 w690522 w005232
  obtain ⟨w349106, w109029, w060774, w605978⟩ := hg a N d F hd w452882 α₁ β₁ w359168 Λ hΛ w736285 w166841 w254759 w344235 w811571 w690522 w005232
  obtain ⟨Ei, w952469, w112169, w946415⟩ := hi a N d F hd w452882 α₁ β₁ w359168 Λ hΛ w736285 w166841 w254759 w344235
  refine ⟨w349106 * Ei, mul_ne_zero w109029 w952469, ?_, fun p _ σ w772245 hkp => ?_⟩
  · calc v023688 (w349106 * Ei) ≤ v023688 w349106 + v023688 Ei := v896959.w291279 _ _
      _ ≤ cg a N d * (1 + Λ) + ci a N d * (1 + Λ) := add_le_add w060774 w112169
      _ = (w639034 cg ci a N d : ℝ) * (1 + Λ) := by
        simp only [w639034, Nat.cast_add]
        ring
  · have hpg : ¬ (p : ℤ) ∣ w349106 := fun h => w772245 (dvd_mul_of_dvd_left h Ei)
    have hpi : ¬ (p : ℤ) ∣ Ei := fun h => w772245 (dvd_mul_of_dvd_right h w349106)
    have w605702 : w359168.IsHomogeneous (a - 1) :=
      w366945 (IsFractionRing.injective (𝓞 F) F) w166841.w605702
    refine ⟨w166841.a1, w166841.N2, ?_, w605702.map _, w946415 p σ hpi hkp, w605978 p σ hpg hkp⟩
    rw [w050614]
    exact w736285.w096168 _

end w439130.D
