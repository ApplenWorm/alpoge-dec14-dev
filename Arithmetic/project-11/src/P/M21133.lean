import P.M20549

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module w439130.D

private def w431179 {R : Type*} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem w339090 {R : Type*} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    w431179 (w691968 G) = G := by
  have h : w431179.comp (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X]))
      ![C X, X]) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [w431179]
    · intro j
      fin_cases j <;> simp [w431179]
  exact RingHom.congr_fun h G

variable {K : Type} [Field K] [NumberField K]

theorem w207169 {G : MvPolynomial (Fin 2) K} {i : K →+* w340002}
    (hG : w650212 (MvPolynomial.map i G)) :
    0 < (w691968 G).natDegree := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  by_contra h0
  have hc : w691968 G = C ((w691968 G).coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  set a := (w691968 G).coeff 0
  have w292498 : G = eval₂ MvPolynomial.C (MvPolynomial.X 0) a := by
    rw [← w339090 G, hc]
    simp [w431179]
  have key : ((MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) w340002 →ₐ[w340002] Ω) :
      MvPolynomial (Fin 2) w340002 →+* Ω).comp
      ((MvPolynomial.map i).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) =
      ((aeval x : w340002[X] →ₐ[w340002] Ω) : w340002[X] →+* Ω).comp (mapRingHom i) := by
    apply Polynomial.ringHom_ext <;> simp
  have ha : aeval x (a.map i) = 0 := by
    have := RingHom.congr_fun key a
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom, RingHom.coe_coe] at this
    rw [← this, ← w292498]
    exact hxy
  have w428092 : a.map i = 0 := by
    by_contra w713276
    exact hx ⟨_, w713276, ha⟩
  have ha0 : a = 0 := (Polynomial.map_eq_zero_iff i.injective).mp w428092
  apply hirr.ne_zero
  rw [w292498, ha0]
  simp

theorem w992033 {G : MvPolynomial (Fin 2) K} {i : K →+* w340002}
    (hG : w650212 (MvPolynomial.map i G))
    (x₀ : K) : (w691968 G).map (evalRingHom x₀) ≠ 0 := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  intro h0
  have hdvd : (C (X - C x₀) : K[X][X]) ∣ w691968 G := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.dvd_iff_isRoot]
    have := congrArg (fun p => p.coeff j) h0
    simpa [Polynomial.coeff_map] using this
  have w956047 : (MvPolynomial.X 0 - MvPolynomial.C x₀ : MvPolynomial (Fin 2) K) ∣ G := by
    have := map_dvd w431179 hdvd
    rw [w339090] at this
    simpa [w431179] using this
  obtain ⟨q, hq⟩ := map_dvd (MvPolynomial.map i) w956047
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := hu.map (MvPolynomial.eval (fun _ => i x₀))
    simp at this
  · have w713276 : MvPolynomial.aeval ![x, y] q ≠ 0 := (hu.map (MvPolynomial.aeval ![x, y])).ne_zero
    have h2 := congrArg (MvPolynomial.aeval ![x, y]) hq
    rw [hxy, map_mul] at h2
    have hsub : x - algebraMap w340002 Ω (i x₀) = 0 := by
      simpa [w713276] using h2.symm
    exact hx (by rw [sub_eq_zero.mp hsub]; exact isAlgebraic_algebraMap _)

end w403962.w578840
