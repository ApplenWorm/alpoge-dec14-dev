module
public import P.M48646
import P.M65979

public section

namespace w387988.w875162.w044109

open w351061 Module Matrix Polynomial

private lemma w580472 {W : WeierstrassCurve v864631} {u v : v864631}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    2 * v + W.a₁ * u + W.a₃ = 0 := by
  rw [two_smul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some] at h2
  have hy := (WeierstrassCurve.Affine.Point.some.inj h2).2
  simp only [WeierstrassCurve.Affine.negY] at hy
  linear_combination hy

private lemma w841527 {W : WeierstrassCurve v864631} {u v : v864631}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    W.twoTorsionPolynomial.toPoly.IsRoot u :=
  WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hT
    (by rwa [two_smul] at h2)

theorem w819648 : w137626 := by
  intro hU w335322 w238149 w201916 w155938 w495493 F _ _ W p _ hΔ w624850 hp w886819
  have : IsAlgClosed v864631 := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ι⟩ : Nonempty (F →+* v864631) := inferInstance
  set w989068 := W.map ι with w752705
  have w744217 : w989068.Δ ≠ 0 := by rw [w752705, WeierstrassCurve.map_Δ]; exact (map_ne_zero ι).2 hΔ
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq w989068.Δ (n := 12) (by norm_num)
  have w522544 : δ ≠ 0 := by rintro rfl; exact w744217 (by rw [← hδ]; ring)
  have w579870 : (δ : ℂ) ≠ 0 := (map_ne_zero (algebraMap v864631 ℂ)).2 w522544
  set w476770 := w989068.map (algebraMap v864631 ℂ) with w506240
  have w018160 : w476770.Δ = (δ : ℂ) ^ 12 := by rw [w506240, WeierstrassCurve.map_Δ, ← hδ, map_pow]; rfl
  have w726338 : w476770.c₄ = ((w989068.c₄ : v864631) : ℂ) := by rw [w506240, WeierstrassCurve.map_c₄]; rfl
  have w312752 : w476770.c₆ = ((w989068.c₆ : v864631) : ℂ) := by rw [w506240, WeierstrassCurve.map_c₆]; rfl
  have hrel : 1728 * (δ : ℂ) ^ 12 = (w989068.c₄ : ℂ) ^ 3 - (w989068.c₆ : ℂ) ^ 2 := by
    rw [← w018160, ← w726338, ← w312752]; exact w476770.c_relation
  obtain ⟨L₀, w706792⟩ := hU w476770 (by rw [w018160]; exact pow_ne_zero _ w579870)
  set c : ℂ := (δ : ℂ) / 6 with hc
  have hc0 : c ≠ 0 := div_ne_zero w579870 (by norm_num)
  obtain ⟨Λ₁, -, -, -, -, -, w866413, w679086⟩ := w335322 L₀ c hc0
  obtain ⟨Λ, w418967, -, -, -, hg₂, hg₃⟩ := w238149 Λ₁
  obtain ⟨L₀', hω₁, hω₂, w455385, hP', hD', w910414, w783983⟩ := w335322 Λ c⁻¹ (inv_ne_zero hc0)
  have w025719 : Λ.g₂ = c⁻¹ ^ 4 * ((w989068.c₄ : ℂ) / 12) := by rw [hg₂, w866413, w706792.1, w726338]
  have w678741 : Λ.g₃ = c⁻¹ ^ 6 * ((w989068.c₆ : ℂ) / 216) := by rw [hg₃, w679086, w706792.2, w312752]
  have hper : w266749 w476770 L₀' := by
    refine ⟨?_, ?_⟩
    · rw [w910414, w025719, w726338]; field_simp
    · rw [w783983, w678741, w312752]; field_simp
  obtain ⟨e, x, y, he, hcov, hxy, w779677⟩ := w495493 w989068 L₀' p w744217 (by omega) hper
  obtain ⟨K, A, w062857, w539050, w776595, hA, w734005⟩ := w201916 F ι W p e hp he hcov w886819
  have hf : w989068.twoTorsionPolynomial.toPoly = W.twoTorsionPolynomial.toPoly.map ι := by
    simp [w752705, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
  have h4 : w989068.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have hcast : ∀ n : ℕ, ((n : v864631) : ℂ) = n := fun n => map_natCast (algebraMap v864631 ℂ) n
  have w790760 : δ ^ 12 ∈ K := by rw [hδ, w752705, WeierstrassCurve.map_Δ]; exact w062857 _
  obtain ⟨L, hKL, w950324, w810517, w191601, hroots⟩ := w155938 K δ w989068.twoTorsionPolynomial.toPoly w539050 w790760
    (Cubic.ne_zero_of_a_ne_zero h4) (Cubic.natDegree_of_a_ne_zero h4).le
    (fun i => by rw [hf, Polynomial.coeff_map]; exact w062857 _)
  have w894928 : ∀ t, ι t ∈ L := fun t => hKL (w062857 t)
  have : FiniteDimensional ℚ L := w950324
  have hNF : NumberField L := ⟨⟩
  have w261616 : 6 / δ ∈ L := div_mem (ofNat_mem L 6) w191601
  have w725841 : w989068.c₄ ∈ L := by rw [w752705, WeierstrassCurve.map_c₄]; exact w894928 _
  have w649127 : w989068.c₆ ∈ L := by rw [w752705, WeierstrassCurve.map_c₆]; exact w894928 _
  have hj : ι (w420111 W) = w989068.c₄ ^ 3 / δ ^ 12 := by
    rw [hδ, w752705, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]; simp only [w420111, map_div₀, map_pow]
  refine ⟨L, hNF, ⟨ι (w420111 W), w894928 _⟩, Λ, A, by omega, ?_, w418967, ?_, hA, ?_⟩
  · let _ : Algebra F L := (ι.codRestrict L w894928).toAlgebra
    exact w387988.w428660 (L := L) (w420111 W)
  · intro α hα
    refine w624850 ((algebraMap v864631 ℂ).comp ι) L₀' (by rw [← WeierstrassCurve.map_map]; exact hper)
      α fun ω hω => ?_
    rw [w455385] at hω ⊢
    rw [mul_left_comm]
    exact hα _ hω
  refine ⟨?_, ?_, ⟨⟨(6 / δ) ^ 4 * w989068.c₄ / 12, div_mem (mul_mem (pow_mem w261616 4) w725841) (ofNat_mem L 12)⟩,
    ⟨(6 / δ) ^ 6 * w989068.c₆ / 216, div_mem (mul_mem (pow_mem w261616 6) w649127) (ofNat_mem L 216)⟩, ?_, ?_⟩,
    fun h a => (6 / δ) ^ 2 * x h a, fun h a => (6 / δ) ^ 3 * y h a, ?_, ?_⟩
  · rw [w025719, w678741]
    calc _ = (6 / (δ : ℂ)) ^ 12 * (((w989068.c₄ : ℂ) ^ 3 - (w989068.c₆ : ℂ) ^ 2) / 1728) := by rw [hc]; ring
      _ = 6 ^ 12 := by rw [← hrel]; field_simp
  · show ((ι (w420111 W) : v864631) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3
    rw [hj, w025719, hc]
    push_cast
    field_simp
    ring
  · show (((6 / δ) ^ 4 * w989068.c₄ / 12 : v864631) : ℂ) = Λ.g₂
    rw [w025719, hc]; push_cast; rw [show ((6 : v864631) : ℂ) = 6 from hcast 6,
      show ((12 : v864631) : ℂ) = 12 from hcast 12]; field_simp
  · show (((6 / δ) ^ 6 * w989068.c₆ / 216 : v864631) : ℂ) = Λ.g₃
    rw [w678741, hc]; push_cast; rw [show ((6 : v864631) : ℂ) = 6 from hcast 6,
      show ((216 : v864631) : ℂ) = 216 from hcast 216]; field_simp
  · intro h a
    have w350140 : w734033 L₀' h a = c⁻¹ * w734033 Λ h a := by
      simp only [w734033, w030968, hω₁, hω₂]; ring
    have hcc : c⁻¹⁻¹ * (c⁻¹ * w734033 Λ h a) = w734033 Λ h a := by field_simp
    obtain ⟨hx, hy⟩ := hxy h a
    rw [w350140, hP', hcc] at hx
    rw [w350140, hD', hcc] at hy
    constructor
    · push_cast; rw [hx, hc, show ((6 : v864631) : ℂ) = 6 from hcast 6]; field_simp
    · push_cast; rw [hy, hc, show ((6 : v864631) : ℂ) = 6 from hcast 6]; field_simp
  · intro σ hσ
    have hfσ : ∀ z ∈ L, σ z = z := (IntermediateField.mem_fixingSubgroup_iff L σ).1 hσ
    obtain ⟨g, hgA, hgU, hsend⟩ := w734005 σ (IntermediateField.fixingSubgroup_antitone hKL hσ)
    have w455493 : w989068.map (σ : v864631 →+* v864631) = w989068 := by
      rw [w752705, WeierstrassCurve.map_map]
      congr 1
      exact RingHom.ext fun t => hfσ _ (w894928 t)
    have h2 : ∀ (u v : v864631) (hT : w989068.toAffine.Nonsingular u v),
        2 • (.some u v hT : w989068.toAffine.Point) = 0 → σ u = u ∧ σ v = v := by
      intro u v hT w944431
      have w625572 : u ∈ L := hroots u (w841527 hT w944431)
      have w573381 : v = -(w989068.a₁ * u + w989068.a₃) / 2 := by
        rw [eq_div_iff two_ne_zero]; linear_combination w580472 hT w944431
      have ha₁ : w989068.a₁ ∈ L := by rw [w752705, WeierstrassCurve.map_a₁]; exact w894928 _
      have ha₃ : w989068.a₃ ∈ L := by rw [w752705, WeierstrassCurve.map_a₃]; exact w894928 _
      refine ⟨hfσ u w625572, hfσ v ?_⟩
      rw [w573381]
      exact div_mem (neg_mem (add_mem (mul_mem ha₁ w625572) ha₃)) (ofNat_mem L 2)
    refine ⟨g, hgA, hgU, fun h a => ?_⟩
    obtain ⟨hx, hy⟩ := w779677 σ g w455493 h2 hsend h a
    exact ⟨by rw [map_mul, hfσ _ (pow_mem w261616 2), hx], by rw [map_mul, hfσ _ (pow_mem w261616 3), hy]⟩

end w387988.w875162.w044109
