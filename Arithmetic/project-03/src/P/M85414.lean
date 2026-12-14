module
public import P.M38405
public import P.M35866
public import P.M01003
public import P.M99292
public import P.M13918

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open Module NumberField IsDedekindDomain w681870
open scoped NNReal ENNReal nonZeroDivisors

namespace v687229

theorem w693740 {K L₁ : Type} [Field K] [NumberField K] [Field L₁] [NumberField L₁] (a : K →+* w687479)
    (e : L₁ →+* w687479) (c : w687479) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (a₂ : L₂ →+* w687479)
      (i : K →+* L₂) (i₁ : L₁ →+* L₂) (c₀ : L₂), a₂.comp i = a ∧ a₂.comp i₁ = e ∧ a₂ c₀ = c := by
  let aQ := a.toRatAlgHom
  let w137746 := e.toRatAlgHom
  haveI : FiniteDimensional ℚ aQ.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField aQ).toLinearEquiv
  haveI : FiniteDimensional ℚ w137746.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField w137746).toLinearEquiv
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {c}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  let F := aQ.fieldRange ⊔ w137746.fieldRange ⊔ IntermediateField.adjoin ℚ {c}
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance, algebraMap F w687479,
    a.codRestrict F.toSubfield fun x => (le_sup_left.trans le_sup_left : aQ.fieldRange ≤ F) ⟨x, rfl⟩,
    e.codRestrict F.toSubfield fun x => (le_sup_right.trans le_sup_left : w137746.fieldRange ≤ F) ⟨x, rfl⟩,
    ⟨c, (le_sup_right : IntermediateField.adjoin ℚ {c} ≤ F) (IntermediateField.mem_adjoin_simple_self ℚ c)⟩,
    ?_, ?_, rfl⟩
  · ext x; rfl
  · ext x; rfl

theorem w302951 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : w219925 L K g} {H₁ H₂ : ℝ} (h : w002538 m H₁) (hH : H₁ ≤ H₂) : w002538 m H₂ := by
  obtain ⟨L₁, _, _, a, h⟩ := h
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, hI, hIs, hle⟩ := h L' K' b hb
  exact ⟨I, hI, hIs, hle.trans hH⟩

theorem w115411 {x : ℝ≥0} {A A' : ℝ≥0∞} {r : ℕ} (hx : 0 < x) (hA : 0 < A) (hA' : A < ⊤) (hB : 0 < A')
    (hB' : A' < ⊤) (h : (x : ℝ≥0∞) ^ 2 * A' ≤ A ^ r) :
    2 * Real.log x + Real.log A'.toReal ≤ r * Real.log A.toReal := by
  have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top hA'.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at h'
  have w921895 : 0 < A.toReal := ENNReal.toReal_pos hA.ne' hA'.ne
  have w633376 : 0 < A'.toReal := ENNReal.toReal_pos hB.ne' hB'.ne
  have hxpos : (0 : ℝ) < x := hx
  have w463900 := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) w633376.ne', Real.log_pow, Real.log_pow] at w463900
  push_cast at w463900
  linarith

theorem w328339 {x y : ℝ≥0} {N N' : ℝ≥0∞} {r : ℕ} (hx : x ≠ 0) (h1 : 1 ≤ (y : ℝ≥0∞) * N')
    (h : (x : ℝ≥0∞) * N' ≤ N ^ r) : 1 ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by
  have hxy : x⁻¹ * y * x = y := by rw [mul_comm x⁻¹ y, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  calc (1 : ℝ≥0∞) ≤ (y : ℝ≥0∞) * N' := h1
    _ = ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * ((x : ℝ≥0∞) * N') := by
      rw [← mul_assoc, ← ENNReal.coe_mul, hxy]
    _ ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by gcongr

end v687229

public theorem w583836 : w748449 := by
  intro w525422 w855251 w098618 w694619 w912555 w498103 K E F _ _ _ _ _ _ a ψ w005232 L E' F' _ _ _ _ _ _ b ψ' w754823
    g g' r m m' c H hr hc hreg w537471 w098827 hloc w075085 hbelow
  classical
  obtain ⟨L₁, _, _, a₁, hm'⟩ := hbelow
  obtain ⟨e₁, he₁⟩ := (w525422 L b).2.2.2 L₁ a₁
  obtain ⟨L₂, _, _, a₂, iK, i₁, c₀, w838541, hi₁, hc₀⟩ := v687229.w693740 a e₁ c
  obtain ⟨⟨K₂, _, _, _, hK₂⟩, hψ₂⟩ := (w855251 K E F a ψ w005232).2 L₂ iK a₂ w838541
  obtain ⟨ψ₂, w098677, w442885, -⟩ := hψ₂ K₂ hK₂
  letI : Algebra K L₂ := iK.toAlgebra
  obtain ⟨m₂, hx₂, hf₂, ha₂⟩ := w734905 g K L₂ E K₂ (algebraMap E K₂) hK₂ m
  obtain ⟨w090030, w127870⟩ := w898377 g K L₂ E K₂ (algebraMap E K₂) m m₂ hK₂ hx₂ hf₂ ha₂
  have hj : a₂.comp (i₁.comp a₁) = b := by rw [← RingHom.comp_assoc, hi₁, he₁]
  obtain ⟨⟨w935589, _, _, _, w965024⟩, w296138⟩ := (w855251 L E' F' b ψ' w754823).2 L₂ (i₁.comp a₁) a₂ hj
  obtain ⟨w029822, w486840, w631900, -⟩ := w296138 w935589 w965024
  obtain ⟨I, hI0, w379589, w213212⟩ := hm' L₂ w935589 i₁ w965024
  have w575759 : ∀ e, w029822 (algebraMap E' w935589 e) = ψ' e := fun e => congrArg (· e) w631900
  have w167635 : ∀ e, ψ₂ (algebraMap E K₂ e) = ψ e := fun e => congrArg (· e) w442885
  have w654677 : c₀ ≠ 0 := by rintro rfl; exact hc (by rw [← hc₀, map_zero])
  have w198582 : v359387 L₂ (algebraMap E' w935589 ∘ fun j => (m'.coord j : E')) := by
    rw [(w694619 L₂ w935589 F' a₂ w029822 w486840 g' 0 _).1]
    have h := (w694619 L E' F' b ψ' w754823 g' 0 (fun j => (m'.coord j : E'))).1.mp ((w098618 L E' g').1 m').1
    convert h using 1
    funext j
    simp [w575759]
  have hN := w912555 L₂ w935589 F' a₂ w029822 w486840 g' (algebraMap E' w935589 m'.coeff)
    (algebraMap E' w935589 ∘ fun j => (m'.coord j : E')) I w198582 hI0 (by rw [w379589]; rfl)
  set J : FractionalIdeal (𝓞 L₂)⁰ L₂ := FractionalIdeal.spanSingleton (𝓞 L₂)⁰ c₀⁻¹ * I with w094489
  have w632629 : J ≠ 0 :=
    mul_ne_zero ((FractionalIdeal.spanSingleton_ne_zero_iff).mpr (inv_ne_zero w654677)) hI0
  have w288145 : ∀ s : w267866, ∃ d ∈ J, 1 ≤ s.v (a₂ d) *
      w922246 s (ψ₂ m₂.coeff) (fun j => ψ₂ (m₂.coord j)) ^ r := by
    intro s
    obtain ⟨c', w869813, h1⟩ := hN s
    refine ⟨c₀⁻¹ * c', FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) w869813, ?_⟩
    have hx : s.v c ≠ 0 := (Valuation.ne_zero_iff s.v).mpr hc
    have hl := hloc s
    simp only [Function.comp_def, w575759] at h1
    simp only [hf₂, hx₂, w167635]
    rw [map_mul, map_inv₀, hc₀, map_mul, map_inv₀]
    exact v687229.w328339 hx h1 hl
  have hD := w498103 L₂ K₂ F a₂ ψ₂ w098677 g m₂ J r w632629 hr (w090030.mpr w098827) w288145
  refine v687229.w302951 (w127870 _ hD) ?_
  have hσ : ∀ σ : L₂ →+* ℂ, 2 * Real.log ‖σ c₀‖ +
      Real.log (m'.w484065 (σ.comp (i₁.comp a₁))).toReal ≤ r * Real.log (m.w484065 (σ.comp iK)).toReal := by
    intro σ
    obtain ⟨τ, hτ⟩ := (w525422 L₂ a₂).2.2.1 σ
    have h := w075085 τ
    have hb : τ.comp b = σ.comp (i₁.comp a₁) := by rw [← hj, ← RingHom.comp_assoc, hτ]
    have ha : τ.comp a = σ.comp iK := by rw [← w838541, ← RingHom.comp_assoc, hτ]
    have hcc : τ c = σ c₀ := by rw [← hc₀, ← hτ]; rfl
    rw [hb, ha, hcc] at h
    have hx : 0 < ‖σ c₀‖₊ := nnnorm_pos.mpr ((map_ne_zero σ).mpr w654677)
    have h' := v687229.w115411 hx (hreg _).1 (hreg _).2 (w537471 _).1 (w537471 _).2 h
    rwa [coe_nnnorm] at h'
  have hsum : 2 * (∑ σ : L₂ →+* ℂ, Real.log ‖σ c₀‖) +
      ∑ σ : L₂ →+* ℂ, Real.log (m'.w484065 (σ.comp (i₁.comp a₁))).toReal ≤
      r * ∑ σ : L₂ →+* ℂ, Real.log (m.w484065 (σ.comp iK)).toReal := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hσ σ
  rw [w424649 L₂ c₀ w654677] at hsum
  have w130404 : (∑ σ : L₂ →+* ℂ, Real.log (m'.w484065 (σ.comp (i₁.comp a₁))).toReal) / finrank ℚ L₂ =
      (∑ t : L →+* ℂ, Real.log (m'.w484065 t).toReal) / finrank ℚ L := by
    letI : Algebra L L₂ := (i₁.comp a₁).toAlgebra
    haveI : IsScalarTower ℚ L L₂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
    exact w654503.w946352 (K := L) (L := L₂) fun t => Real.log (m'.w484065 t).toReal
  have w291209 : (Algebra.norm ℚ c₀ : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr w654677
  have w280082 : (FractionalIdeal.absNorm I : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0
  have w946225 : Real.log (FractionalIdeal.absNorm J) =
      -Real.log |(Algebra.norm ℚ c₀ : ℝ)| + Real.log (FractionalIdeal.absNorm I) := by
    have hinv : Algebra.norm ℚ c₀⁻¹ = (Algebra.norm ℚ c₀)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ w654677, map_one])
    rw [w094489, map_mul, FractionalIdeal.absNorm_span_singleton, hinv, abs_inv, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_abs, Real.log_mul (inv_ne_zero (abs_ne_zero.mpr w291209)) w280082, Real.log_inv]
  have w700247 : ∀ σ : L₂ →+* ℂ, m₂.w484065 σ = m.w484065 (σ.comp iK) := fun σ => ha₂ σ
  beta_reduce at w213212
  rw [← Finset.sum_div] at w213212
  simp only [w700247]
  rw [w946225, ← Finset.sum_div]
  have hn₂ : (0 : ℝ) < finrank ℚ L₂ := by exact_mod_cast Module.finrank_pos
  have w607361 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w227885 : (0 : ℝ) < r := by exact_mod_cast hr
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m.w484065 (σ.comp iK)).toReal) = S at hsum ⊢
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m'.w484065 (σ.comp (i₁.comp a₁))).toReal) = T₂ at hsum w130404
  generalize (∑ t : L →+* ℂ, Real.log (m'.w484065 t).toReal) = T at w130404 w213212
  generalize Real.log |(Algebra.norm ℚ c₀ : ℝ)| = N₂ at hsum ⊢
  generalize Real.log (FractionalIdeal.absNorm I : ℝ) = w523171 at w213212 ⊢
  generalize (finrank ℚ L₂ : ℝ) = n₂ at hn₂ w130404 w213212 ⊢
  generalize (finrank ℚ L : ℝ) = w663594 at w607361 w130404 w213212
  generalize (r : ℝ) = rr at w227885 hsum ⊢
  have hT : T₂ = n₂ * (T / w663594) := by rw [← w130404]; field_simp
  have key : -((-N₂ + w523171) / rr + S / 2) / n₂ ≤ -(w523171 / n₂ + T / 2 / w663594) / rr := by
    rw [div_le_div_iff₀ hn₂ w227885]
    have e1 : ((-N₂ + w523171) / rr + S / 2) * rr = -N₂ + w523171 + rr * S / 2 := by
      rw [add_mul, div_mul_cancel₀ _ w227885.ne']; ring
    have e2 : (w523171 / n₂ + T / 2 / w663594) * n₂ = w523171 + T₂ / 2 := by
      rw [add_mul, div_mul_cancel₀ _ hn₂.ne', hT]; ring
    rw [neg_mul, neg_mul, e1, e2]
    linarith
  have h2 := div_le_div_of_nonneg_right w213212 w227885.le
  linarith

end w439130.w611278.Dual
