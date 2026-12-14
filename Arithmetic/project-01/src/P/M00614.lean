module
public import P.M08599
public import P.M45955
public import P.M98355
public import P.M31054
public import P.M32321
public import P.M46523
public import P.M75612
public import P.M39280

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w058998
open NumberField IsDedekindDomain MvPolynomial
open w439130.w611278.w681870.w217716

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w833409 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {u : Fin g → K}
    (hu : AlgebraicIndependent L u) {x : K} (hx : IsAlgebraic (IntermediateField.adjoin L (Set.range u)) x) :
    ∃ P : MvPolynomial (Fin g) L, P ≠ 0 ∧ IsIntegral (Algebra.adjoin L (Set.range u)) (aeval u P * x) := by
  have h : IsAlgebraic (Algebra.adjoin L (Set.range u)) x :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin L (Set.range u)) (IntermediateField.adjoin L (Set.range u))
      K).2 hx
  obtain ⟨y, hy, hint⟩ := h.exists_integral_multiple
  have hyr : (y : K) ∈ (MvPolynomial.aeval u : MvPolynomial (Fin g) L →ₐ[L] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact y.2
  obtain ⟨P, hP⟩ := hyr
  replace hP : aeval u P = (y : K) := hP
  refine ⟨P, fun h0 => hy (Subtype.ext ?_), ?_⟩
  · rw [← hP, h0, map_zero]
    rfl
  · rw [hP]
    exact hint

theorem w233384 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {u : Fin g → K} {O : ValuationSubring K} (hu : AlgebraicIndependent L u)
    (hG : w481207 w u O) (w764786 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (w107972 : ∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) {P : MvPolynomial (Fin g) L}
    (hle : ∀ d, w.valuation L (P.coeff d) ≤ 1) {d₀ : Fin g →₀ ℕ} (hd₀ : w.valuation L (P.coeff d₀) = 1) :
    O.valuation (aeval u P) = 1 := by
  have w399561 : O.valuation (aeval u P) ≤ 1 := (O.valuation_le_one_iff _).2 ((hG P).2 hle)
  refine le_antisymm w399561 ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hc⟩ := w107972 (aeval u P)
  have w713276 : aeval u P ≠ 0 := by
    intro h0
    have hP0 : P = 0 := hu (by rw [h0, map_zero])
    rw [hP0] at hd₀
    simp at hd₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact w713276 hc
  have w732638 : O.valuation (algebraMap L K c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero _).2 hc0
  have hQ : aeval u (C c⁻¹ * P) ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul (aeval u), aeval_C, map_mul O.valuation, hc, map_inv₀ (algebraMap L K),
      map_inv₀ O.valuation, inv_mul_cancel₀ w732638]
  have w639332 := (hG _).1 hQ d₀
  rw [MvPolynomial.coeff_C_mul, map_mul, hd₀, mul_one] at w639332
  have hinv : algebraMap L K c⁻¹ ∈ O := (w764786 _).2 w639332
  rw [← O.valuation_le_one_iff, map_inv₀ (algebraMap L K), map_inv₀ O.valuation, ← hc] at hinv
  have w221587 : O.valuation (aeval u P) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact w713276
  have h1 : (O.valuation (aeval u P))⁻¹ * O.valuation (aeval u P) ≤ 1 * O.valuation (aeval u P) :=
    mul_le_mul' hinv le_rfl
  rw [inv_mul_cancel₀ w221587, one_mul] at h1
  exact absurd (h1.trans_lt hlt) (lt_irrefl 1)

theorem w346025 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {v : Fin g → K} {θ : K}
    {f : Polynomial (MvPolynomial (Fin g) L)} (hadj : IntermediateField.adjoin L (Set.range v ∪ {θ}) = ⊤)
    (w295639 : f.Monic) (w432456 : f.eval₂ (MvPolynomial.aeval v).toRingHom θ = 0) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range v)) K := by
  set E := IntermediateField.adjoin L (Set.range v)
  let w694725 : Fin g → E := fun j => ⟨v j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hcomp : (algebraMap E K).comp (MvPolynomial.aeval (R := L) w694725).toRingHom = (MvPolynomial.aeval (R := L) v).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp [w694725]
    · simp [w694725]
  have hθ : IsIntegral E θ := by
    refine ⟨f.map (MvPolynomial.aeval (R := L) w694725).toRingHom, w295639.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact w432456
  have htop : IntermediateField.adjoin E {θ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective L
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top]
    exact hadj
  have hfin : FiniteDimensional E (IntermediateField.adjoin E {θ}) := IntermediateField.adjoin.finiteDimensional hθ
  haveI : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem w055535 {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
    [Algebra K K'] {b : L →+* L'} (hb : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K)) {g : ℕ}
    (u : Fin g → K) (P : MvPolynomial (Fin g) L) :
    algebraMap K K' (aeval u P) = aeval (algebraMap K K' ∘ u) (P.map b) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map, hb]

theorem w899771 {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (w768197 : w135282) {w' : HeightOneSpectrum (𝓞 L')} {O' : Subalgebra (𝓞 L') K'} {T : Fin g → K'} {φ : K'}
    (w003287 : w681870.w449565 w' O' T) (w018247 : φ ≠ 0) (hφ' : φ⁻¹ ∈ O') {c : L'}
    (hc : c ∈ w681870.w170831 L' (𝓞 L')
      (φ • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (T j))) :
    w'.valuation L' c ≤ 1 := by
  have hreg := hc O' w003287.smooth fun r => by
    first
    | exact O'.algebraMap_mem r
    | (rw [← IsScalarTower.algebraMap_apply]; exact O'.algebraMap_mem r)
  obtain ⟨G, hG, heq⟩ := w115538.w164412 O'.toSubring T w003287.span _ hreg
  have hι : exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (T j)) ≠ 0 := by
    have := ((w768197 L' K' g T).2.1).1 w003287.indep
    simpa [v489398] using this
  rw [smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at heq
  have w388551 : algebraMap L' K' c * φ = G := sub_eq_zero.1 (heq.resolve_right hι)
  have w515693 : algebraMap L' K' c ∈ O' := by
    have : algebraMap L' K' c = G * φ⁻¹ := by rw [← w388551, mul_assoc, mul_inv_cancel₀ w018247, mul_one]
    rw [this]
    exact O'.mul_mem hG hφ'
  exact (w003287.above c).1 w515693

theorem w008718 (hA : w127524) (hB : w736223) (w768197 : w135282) : w058998 := by
  intro L K F _ _ _ _ _ _ a ψ w005232 g m
  classical
  have halg := hA L K F a ψ w005232
  set u : Fin g → K := fun j => (m.coord j : K) with hu
  have w802162 : IsTranscendenceBasis L u := m.isTranscendenceBasis
  have hind : AlgebraicIndependent L u := w802162.1
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K := hB L K g m
  obtain ⟨θ, f, A, B, D, hadj, w295639, w432456, w358853, hD⟩ :=
    w039529.w477814 L K g u hind hfin
  set φ : K := (m.coeff : K) with w121837
  have hφ : φ ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  obtain ⟨P₁, hP₁, hs₁⟩ := w833409 hind (Algebra.IsAlgebraic.isAlgebraic φ)
  obtain ⟨P₂, hP₂, hs₂⟩ := w833409 hind (Algebra.IsAlgebraic.isAlgebraic φ⁻¹)
  obtain ⟨d₁, hd₁⟩ := MvPolynomial.ne_zero_iff.1 hP₁
  obtain ⟨d₂, hd₂⟩ := MvPolynomial.ne_zero_iff.1 hP₂
  let s : Fin 2 → K := ![aeval u P₁ * φ, aeval u P₂ * φ⁻¹]
  let e : (P₁.support ⊕ P₂.support) ⊕ Fin 2 → L :=
    Sum.elim (Sum.elim (fun d => P₁.coeff d) (fun d => P₂.coeff d)) ![(P₁.coeff d₁)⁻¹, (P₂.coeff d₂)⁻¹]
  have hint : ∀ i, IsIntegral (Algebra.adjoin L (Set.range u)) (s i) := by
    intro i
    fin_cases i
    · exact hs₁
    · exact hs₂
  obtain ⟨S, hS⟩ := w039529.v037842 L K g u θ f A B D (Fin 2) _ s e w802162 halg hadj w432456 hD hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' c hc hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hcomp : w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨w105903, w322553, w833937, hf, hB', w348618, w093420, he, hs⟩ := hS L' K' b (algebraMap K K') hcomp w' hw'
  have w184031 : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) K' :=
    w346025 w322553 (w295639.map _) w833937
  obtain ⟨O, w741284, w764786, hrank⟩ := w439130.w611278.w625791 L' K' g (algebraMap K K' ∘ u) w' w105903
    (Algebra.IsAlgebraic.of_finite _ _)
  have w638319 : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) w358853
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨w107972, hres⟩ := w039529.w793029 L' K' g (algebraMap K K' ∘ u) (algebraMap K K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O w322553 (w295639.map _) w833937 w638319
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using w348618 d)
    (by obtain ⟨d, hd⟩ := w093420; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    w741284 w764786 hrank
  obtain ⟨O', w716877, w003287⟩ := w681870.w026205 L' K' g w' O (algebraMap K K' ∘ u) w105903 w184031 w741284 w107972 hres
  have w639332 : ∀ (P : MvPolynomial (Fin g) L), (∀ d ∈ P.support, w'.valuation L' (b (P.coeff d)) ≤ 1) →
      ∀ d, w'.valuation L' ((P.map b).coeff d) ≤ 1 := by
    intro P hP d
    rw [MvPolynomial.coeff_map]
    by_cases hd : d ∈ P.support
    · exact hP d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le'
  have hunit : ∀ (x : L), x ≠ 0 → w'.valuation L' (b x) ≤ 1 → w'.valuation L' (b x⁻¹) ≤ 1 →
      w'.valuation L' (b x) = 1 := by
    intro x hx h1 h2
    have w728137 : w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : _) = w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) := w728137.symm
      _ ≤ w'.valuation L' (b x) * 1 := mul_le_mul' le_rfl h2
      _ = w'.valuation L' (b x) := mul_one _
  have hv₁ : O.valuation (aeval (algebraMap K K' ∘ u) (P₁.map b)) = 1 :=
    w233384 w105903 w741284 w764786 w107972 (w639332 P₁ fun d hd => he (Sum.inl (Sum.inl ⟨d, hd⟩)))
      (d₀ := d₁) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₁ (he (Sum.inl (Sum.inl ⟨d₁, MvPolynomial.mem_support_iff.2 hd₁⟩))) (he (Sum.inr 0)))
  have hv₂ : O.valuation (aeval (algebraMap K K' ∘ u) (P₂.map b)) = 1 :=
    w233384 w105903 w741284 w764786 w107972 (w639332 P₂ fun d hd => he (Sum.inl (Sum.inr ⟨d, hd⟩)))
      (d₀ := d₂) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₂ (he (Sum.inl (Sum.inr ⟨d₂, MvPolynomial.mem_support_iff.2 hd₂⟩))) (he (Sum.inr 1)))
  have hb' : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K) := hcomp.1.symm
  have hmem : ∀ (P : MvPolynomial (Fin g) L) (x : K), O.valuation (aeval (algebraMap K K' ∘ u) (P.map b)) = 1 →
      algebraMap K K' (aeval u P * x) ∈ O → algebraMap K K' x ∈ O := by
    intro P x w573381 hx
    rw [map_mul, w055535 hb'] at hx
    rw [← O.valuation_le_one_iff] at hx ⊢
    rwa [map_mul, w573381, one_mul] at hx
  have w720060 : algebraMap K K' φ ∈ O := hmem P₁ φ hv₁ (hs O w741284 0)
  have w585557 : (algebraMap K K' φ)⁻¹ ∈ O := by
    rw [← map_inv₀]
    exact hmem P₂ φ⁻¹ hv₂ (hs O w741284 1)
  refine w899771 w768197 w003287 ((map_ne_zero _).2 hφ)
    (by rw [← SetLike.mem_coe, w716877]; exact w585557) ?_
  exact hc

end w439130.w611278.Dual.w058998

namespace w439130.w611278.Dual

public theorem w493851 : w404593 :=
  w058998.w008718 w058998.w399898 w058998.w387847

end w439130.w611278.Dual
