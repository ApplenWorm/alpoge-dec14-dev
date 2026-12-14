import P.M55803

noncomputable section

namespace w439130.w824234

open MvPolynomial Module V.w052580

namespace w310896

variable {K : Type} [Field K] [CharZero K]

theorem w899999 {σ : Type} (f : MvPolynomial σ ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ g : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) g = C (N : ℚ) * f := by
  refine MvPolynomial.induction_on' f (fun s c => ?_) (fun p q hp hq => ?_)
  · refine ⟨c.den, c.den_nz, monomial s c.num, ?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  · obtain ⟨N, hN, g, hg⟩ := hp
    obtain ⟨N', hN', g', hg'⟩ := hq
    refine ⟨N * N', mul_ne_zero hN hN', C (N' : ℤ) * g + C (N : ℤ) * g', ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, hg, hg']
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring

theorem w014352 (x : ℕ → K) (g : MvPolynomial ℕ ℤ) :
    aeval x (map (algebraMap ℤ ℚ) g) = aeval x g := by
  rw [aeval_def, aeval_def, eval₂_map,
    show (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K from Subsingleton.elim _ _]

theorem w936188 (D : Derivation ℚ K K) (x : ℕ → K) (hx : ∀ i, i ≠ 0 → D (x i) = 0)
    (f : MvPolynomial ℕ ℤ) : D (aeval x f) = aeval x (pderiv 0 f) * D (x 0) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, (pderiv 0).leibniz, map_add]
    rcases eq_or_ne i 0 with rfl | hi
    · simp
      ring
    · simp [pderiv_X_of_ne hi, hx i hi]
      ring

def v779970 {n : ℕ} (a : K) (t : Fin n → K) : ℕ → K := v189870 a ((List.ofFn t).getD · 0)

omit [CharZero K] in
theorem w197058 {n : ℕ} (a : K) (t : Fin n → K) (i : Fin n) : v779970 a t (i + 1) = t i := by
  show (List.ofFn t).getD i 0 = t i
  simp [List.getD_eq_getElem?_getD]

omit [CharZero K] in
theorem w222048 {n : ℕ} (a : K) (t : Fin n → K) {j : ℕ} (hj : n ≤ j) :
    v779970 a t (j + 1) = 0 := by
  show (List.ofFn t).getD j 0 = 0
  simp [List.getD_eq_getElem?_getD, hj]

theorem w409677 {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (a : K) :
    ∃ f : MvPolynomial ℕ ℤ, aeval (v779970 a t) f = 0 ∧ aeval (v779970 a t) (pderiv 0 f) ≠ 0 := by
  classical
  let ψ : MvPolynomial (Fin n) ℚ →+* K := (aeval t).toRingHom
  have hψ : Function.Injective ψ := algebraicIndependent_iff_injective_aeval.1 ht.1
  have hex : ∃ d, ∃ P : Polynomial (MvPolynomial (Fin n) ℚ), P ≠ 0 ∧ P.eval₂ ψ a = 0 ∧
      P.natDegree = d := by
    obtain ⟨p, hp0, hpa⟩ := (ht.isAlgebraic.isAlgebraic a : IsAlgebraic _ a)
    let e := ht.1.aevalEquiv
    have hcomp : ψ.comp e.symm.toRingEquiv.toRingHom = algebraMap _ K := by
      ext y
      have := ht.1.algebraMap_aevalEquiv (e.symm y)
      rw [AlgEquiv.apply_symm_apply] at this
      exact this.symm
    refine ⟨_, p.map e.symm.toRingEquiv.toRingHom, ?_, ?_, rfl⟩
    · exact (Polynomial.map_ne_zero_iff e.symm.injective).2 hp0
    · rw [Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def, hpa]
  obtain ⟨P, hP0, hPa, w513159⟩ := Nat.find_spec hex
  have hd : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hPa
    apply hP0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hψ (hPa.trans (map_zero ψ).symm), Polynomial.C_0]
  have hD : P.derivative.eval₂ ψ a ≠ 0 := by
    intro h
    have w713276 : P.derivative ≠ 0 := fun h' =>
      hd (Polynomial.derivative_eq_zero.1 h')
    have h1 := Nat.find_min' hex ⟨P.derivative, w713276, h, rfl⟩
    have h2 := Polynomial.natDegree_derivative_lt hd
    omega
  let φ : MvPolynomial (Fin n) ℚ →+* MvPolynomial ℕ ℚ :=
    (rename fun i : Fin n => (i : ℕ) + 1).toRingHom
  have hφ : ∀ c, pderiv 0 (φ c) = 0 := fun c => pderiv_eq_zero_of_notMem_vars fun h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename _ c h)
    omega
  have hchain : ∀ Q : Polynomial (MvPolynomial (Fin n) ℚ),
      pderiv 0 (Q.eval₂ φ (X 0)) = Q.derivative.eval₂ φ (X 0) := by
    intro Q
    refine Polynomial.induction_on' Q (fun p q hp hq => ?_) (fun k c => ?_)
    · simp [hp, hq]
    · rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
        Derivation.leibniz, Derivation.leibniz_pow, hφ, pderiv_X_self]
      simp [nsmul_eq_mul, map_mul, map_natCast]
      ring
  have w000881 : ∀ Q : Polynomial (MvPolynomial (Fin n) ℚ),
      aeval (v779970 a t) (Q.eval₂ φ (X 0)) = Q.eval₂ ψ a := by
    intro Q
    have hc : (aeval (v779970 a t)).toRingHom.comp φ = ψ := by
      ext c
      · simp [φ, ψ]
      · simp [φ, ψ, w197058]
    have := Polynomial.hom_eval₂ Q φ (aeval (v779970 a t)).toRingHom (X 0)
    rw [hc] at this
    simpa [v779970, v189870] using this
  obtain ⟨N, hN, g, hg⟩ := w899999 (P.eval₂ φ (X 0))
  have hN' : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN
  refine ⟨g, ?_, ?_⟩
  · rw [← w014352, hg, map_mul, w000881, hPa, mul_zero]
  · rw [← w014352, ← pderiv_map, hg, pderiv_C_mul, map_mul, hchain, w000881]
    simpa using mul_ne_zero hN' hD

theorem v281767 (w005232 : w173926) {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t)
    (a : K) : ∃ Q : v107705, Q.val (v189870 a ((List.ofFn t).getD · 0)) = 0 ∧
      (Q.v187407 0).val (v189870 a ((List.ofFn t).getD · 0)) ≠ 0 := by
  obtain ⟨f, hf, hf'⟩ := w409677 ht a
  obtain ⟨r, hr, -⟩ := (w005232 [] []).2.2.2.2.2.2 f
  refine ⟨r, ?_, ?_⟩
  · rw [(w005232 r []).2.2.2.2.2.1 K, hr]
    exact hf
  · rw [(w005232 (r.v187407 0) []).2.2.2.2.2.1 K, (w005232 r []).2.2.2.1 0, hr]
    exact hf'

theorem w181630 {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t)
    (D : Derivation ℚ K K) (hD : ∀ i, D (t i) = 0) (a : K) : D a = 0 := by
  obtain ⟨f, hf, hf'⟩ := w409677 ht a
  have h := w936188 D (v779970 a t) (fun i hi => ?_) f
  · rw [hf, map_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hf'
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    by_cases hj : j < n
    · rw [show j.succ = ((⟨j, hj⟩ : Fin n) : ℕ) + 1 from rfl, w197058]
      exact hD _
    · rw [Nat.succ_eq_add_one, w222048 a t (not_lt.1 hj), map_zero]

def w462765 {n : ℕ} (t : Fin n → K) : Derivation ℚ K K →ₗ[K] (Fin n → K) where
  toFun D i := D (t i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

end w310896

open w310896 in
theorem w180213 : w310896 := by
  intro w005232 w197245 K _ _ n t ht
  refine ⟨?_, fun a => v281767 w005232 ht a⟩
  obtain ⟨b⟩ := w197245 K n ⟨t, ht⟩
  have hinj : Function.Injective (w462765 t) := by
    refine (injective_iff_map_eq_zero _).2 fun D hD => Derivation.ext fun a => ?_
    exact w181630 ht D (fun i => congr_fun hD i) a
  have : FiniteDimensional K (Derivation ℚ K K) := Module.Finite.of_basis b
  let e := (w462765 t).linearEquivOfInjective hinj (by simp [Module.finrank_eq_card_basis b])
  refine ⟨(Pi.basisFun K (Fin n)).map e.symm, fun l a => ?_⟩
  have h2 := congr_fun (e.apply_symm_apply (Pi.basisFun K (Fin n) l)) a
  rw [LinearMap.linearEquivOfInjective_apply] at h2
  simpa [w462765, Pi.single_apply, eq_comm] using h2

end w439130.w824234
