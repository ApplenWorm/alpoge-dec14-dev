module
public import P.M39924
public import P.M62728
public import P.M30387
public import P.M62546
public import P.M51855
public import P.M90021
public import P.M90446
public import P.M30408
public import P.M56573

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma w417726 {p : ℕ} [Fact p.Prime] {z : ℂ}
    (hz : z ∈ w012249 p) : IsIntegral ℤ z := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : w012249 p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma w810313 {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (κ' : K →+* ℂ) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∀ x ∈ w012249 p, x ∈ κ'.fieldRange := by
  have h1 : IsPrimitiveRoot (κ' ζ) p := hζ.map_of_injective κ'.injective
  have w462571 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one w462571
  have hle : w012249 p ≤ κ'.fieldRange.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    show z ∈ κ'.fieldRange
    exact RingHom.mem_fieldRange.2 ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  exact fun x hx => hle hx

private lemma w867429 {R' K E : Type*} [CommRing R'] [Field K] [Field E] (σ : K →+* E)
    (f : R' →+* K) (Q : Polynomial (MvPolynomial (Fin 2) R')) (x₀ x₁ y : K) (e : ℕ)
    (w157548 : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (w376912 f Q x₀).coeff i)
    (hy : (w147784 (w376912 f Q x₀) x₁ e).IsRoot y) :
    (∀ i, (X - C (σ x₁)) ^ ((Q.natDegree - i) * e) ∣ (w376912 (σ.comp f) Q (σ x₀)).coeff i) ∧
      (w147784 (w376912 (σ.comp f) Q (σ x₀)) (σ x₁) e).IsRoot (σ y) := by
  have w428092 : (w376912 f Q x₀).map (mapRingHom σ) = w376912 (σ.comp f) Q (σ x₀) := by
    unfold w376912
    rw [Polynomial.map_map]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · fin_cases i <;> simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [← w428092, Polynomial.coeff_map]
    simpa using map_dvd (mapRingHom σ) (w157548 i)
  · rw [← w428092, ← w761143]
    exact hy.map

private lemma w152924 {p N e E : ℕ} (hp : 10 ^ 40 ≤ p) (he : e ≤ 10 ^ 8 * N) {g : ℝ} (hg : 0 < g) :
    ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E)) ≤
      (E : ℝ) * ⌈g⌉₊ * ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  have h4 := w968383 hp
  have hN : (0 : ℝ) ≤ N := by positivity
  have w681963 : (e : ℝ) ≤ 10 ^ 8 * N := by exact_mod_cast he
  have hX : (N : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 4) ≤
      (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hN]
  have hg' : g ≤ ⌈g⌉₊ := Nat.le_ceil g
  calc ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E))
        = E * g * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by push_cast; ring
    _ ≤ E * ⌈g⌉₊ * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by gcongr
    _ ≤ _ := by gcongr

theorem w169086 {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] [Algebra L M'] [IsScalarTower L M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = w949631 (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = w709496 k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (w249735 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : w478571 L M W p κ ζ) (w436931 : w420111 W = j 0) (γ₀ : SL(2, ℤ)) (w242663 : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (w014942 : ∀ c : ℕ, c = 0 ∨ c = 1728 → w128397 κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (w051453 : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (w949631 (ofComplex z) - w949631 (τ 1)) ^ e * H z)
    (w703266 : e ≤ A / p) (ρ : M') (hρ : κ' ρ = H (τ 1)) (w401770 : ρ ≠ 0)
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ)
    (w512847 : ∀ w ∈ Z, w698702 w (6 * p : L) = 0 ∧ 0 ≤ w698702 w (j 0) ∧ 0 < g w ∧ g w ≤ w698702 w (j 0 - j 1) ∧
             (∀ c : L, c = 0 ∨ c = 1728 → 0 < w698702 w (j 0 - c) → g w ≤ w698702 w (j 0 - c)) ∧
             ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
               ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    (∀ w' : HeightOneSpectrum (𝓞 M'), w100872 p A (2 * N) ρ
      (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) w'
      ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * ∑ w ∈ Z,
        if w262961 w' w then g w * w191320 (F := L) w' else 0)) ∧
    ∀ σ : M' →+* ℂ, log ‖σ ρ‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) *
      (log⁺ ‖σ (algebraMap L M' (j 0))‖ + log⁺ ‖σ (algebraMap L M' (j 1))‖ + log p ^ 3) := by
  have hι : ∀ x : L, κ' (algebraMap L M' x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply L M M']
    exact (RingHom.congr_fun hκ' _).trans (RingHom.congr_fun w249735 x)
  have hE : ∀ x ∈ w012249 p, x ∈ κ'.fieldRange :=
    w810313 κ' (hζ.map_of_injective (algebraMap M M').injective)
  have hcoe : ∀ y : M', ((κ'.rangeRestrictFieldEquiv y : κ'.fieldRange) : ℂ) = κ' y := fun y =>
    RingHom.rangeRestrictFieldEquiv_apply_coe κ' y
  obtain ⟨Q, hQ, w795580, hφ⟩ := w076961.w501029 hR
  obtain ⟨φ₀, -, hφ₀, w358782⟩ := hφ (RingEquiv.refl _)
  have hfac : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (w012249 p).subtype
      ![w949631 z₁, w949631 z₂]) = ∏ ψ ∈ Finset.univ.filter
        (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t), (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    have h := w358782 z₁ z₂
    rw [RingEquiv.toRingHom_refl, RingHom.comp_id] at h
    simpa only [hφ₀ rfl] using h
  have hj0 : w949631 (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have w548562 : w949631 (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply ι.injective
    rw [h, map_ofNat]
  have hx : ∀ i, ((κ'.rangeRestrictFieldEquiv (algebraMap L M' (j i)) : κ'.fieldRange) : ℂ) =
      w949631 (τ i) := fun i => by rw [hcoe, hι, (hτ i).1]
  have w815617 : H (τ 1) ∈ κ'.fieldRange := by
    rw [← hρ]
    exact RingHom.mem_fieldRange.2 ⟨ρ, rfl⟩
  have w751302 : (⟨H (τ 1), w815617⟩ : κ'.fieldRange) = κ'.rangeRestrictFieldEquiv ρ :=
    Subtype.ext ((hcoe ρ).trans hρ).symm
  obtain ⟨w157548, w432456⟩ := w807250 hR Q hQ hfac ψ hψ (τ 0) (τ 1) hj0 w548562 e hle
    H hH.continuousAt w051453 κ'.fieldRange hE _ _ (hx 0) (hx 1) w815617
  rw [w751302] at w432456
  have hsymm : ∀ y : M', κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (κ'.rangeRestrictFieldEquiv y) = y := fun y => κ'.rangeRestrictFieldEquiv.symm_apply_apply y
  refine ⟨fun w' => ?_, fun σ => ?_⟩
  · obtain ⟨w662915, w833937⟩ := w867429 κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (w440014 p κ'.fieldRange hE) Q _ _ _ e w157548 w432456
    rw [hsymm, hsymm] at w662915
    rw [hsymm, hsymm, hsymm] at w833937
    have hθ : ∀ x, IsIntegral ℤ ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
        (w440014 p κ'.fieldRange hE)) x) := fun x => by
      rw [← isIntegral_algHom_iff κ'.toIntAlgHom κ'.injective]
      have h : κ'.toIntAlgHom ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
          (w440014 p κ'.fieldRange hE)) x) = (x : ℂ) := by
        show κ' (κ'.rangeRestrictFieldEquiv.symm (w440014 p κ'.fieldRange hE x)) = (x : ℂ)
        rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
        rfl
      rw [h]
      exact w417726 x.2
    have hbase := w260150 w' _ hθ Q hQ A p w795580 _ _ e w662915 ρ
      w833937
    unfold w100872
    by_cases hex : ∃ w ∈ Z, w262961 w' w
    · obtain ⟨w, w395399, hw'⟩ := hex
      have hsum : (∑ v ∈ Z, if w262961 w' v then g v * (w191320 (F := L) w' : ℝ)
          else 0) = g w * w191320 (F := L) w' := by
        rw [Finset.sum_eq_single w]
        · simp [hw']
        · intro v _ hvw
          have w573381 : ¬ w262961 w' v := fun w573381 => hvw (HeightOneSpectrum.ext (w573381.symm.trans hw'))
          simp [w573381]
        · intro h
          exact absurd w395399 h
      let w'' : HeightOneSpectrum (𝓞 M) := HeightOneSpectrum.under (𝓞 M) w'
      have h₁ : w262961 w' w'' := rfl
      have h₂ : w262961 w'' w := by
        show Ideal.comap _ (Ideal.comap _ _) = w.asIdeal
        rw [← hw', Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      have hloc := w694378 ι hp τ j ξ hτ hζ w249735 hΔ P w436931 γ₀ w242663 κ' hκ' w014942 hR ψ hψ e
        hle H hH w051453 ρ hρ w401770 w w'' w' h₁ h₂ (g w) (w512847 w w395399)
      have he : e ≤ 10 ^ 8 * N := w703266.trans (Nat.div_le_of_le_mul (by
        calc A ≤ 10 ^ 8 * p * N := hR.pole
          _ = p * (10 ^ 8 * N) := by ring))
      have w169087 := w152924 (E := w191320 (F := M) w' * w191320 (F := L) w'')
        hp he (w512847 w w395399).2.2.1
      have hpb : w642484 p A w' (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) ≤ 0 := by
        unfold w642484
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (add_nonpos (min_le_left _ _) (min_le_left _ _))
      rw [hsum, w762429 w w'' w' h₁ h₂]
      linarith
    · have hsum : (∑ v ∈ Z, if w262961 w' v then g v * (w191320 (F := L) w' : ℝ)
          else 0) = 0 :=
        Finset.sum_eq_zero fun v w573381 => by
          simp [show ¬ w262961 w' v from fun h => hex ⟨v, w573381, h⟩]
      rw [hsum, mul_zero, mul_zero, add_zero]
      exact hbase
  · have h := w330700 hp hR Q hQ
      (fun σ' => by
        obtain ⟨φ', h1, -, h3⟩ := hφ σ'
        exact ⟨φ', h1, h3⟩) κ'.fieldRange hE _ _ _ e w157548 w432456
      (σ.comp κ'.rangeRestrictFieldEquiv.symm.toRingHom)
    simpa only [RingHom.comp_apply, hsymm] using h

end w387988.v622112
