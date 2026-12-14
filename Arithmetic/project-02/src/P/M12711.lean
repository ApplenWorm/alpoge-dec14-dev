import P.M09847
import P.M02111

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

namespace w269476

theorem low {K : Type} [Field K] {μ : Valuation K ℝ≥0} {θ φ : K} {ρ : ℝ} {w : ℕ} (w965683 : θ ≠ 0) (hρ : 0 < ρ)
    (h1 : (μ θ : ℝ) * ρ ≤ 1) (h2 : μ (φ / θ ^ w) ≤ 1) : (μ φ : ℝ) * ρ ^ w ≤ 1 := by
  have e : μ φ = μ (φ / θ ^ w) * μ θ ^ w := by
    rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero w w965683)]
  rw [e, NNReal.coe_mul, NNReal.coe_pow, mul_assoc, ← mul_pow]
  exact mul_le_one₀ (by exact_mod_cast h2) (pow_nonneg (mul_nonneg (NNReal.coe_nonneg _) hρ.le) _)
    (pow_le_one₀ (mul_nonneg (NNReal.coe_nonneg _) hρ.le) h1)

end w269476

theorem w450869 : w269476 := by
  intro hPL w204204 w147088 w489504 hW hO F K _ _ _ _ _ _ n C X s N g ν b l W hP hgen hg w390048 w160814 hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨P⟩ := hPL.w473136 F
  have w795580 : v957260 X ≤ N := by have := hP.le; omega
  refine ⟨G, fun w hw j => (h1 w (w390048 w hw)).2 j, fun v β hA w573381 => ?_⟩
  have w624338 : ∀ x, v x = (β x : ℝ) := fun x => congrFun w573381 x
  have w974297 : v (N.factorial : w687479) = 1 := hA.v032665 w160814
  have w621846 : β (N.factorial : w687479) = 1 := by
    have := w974297; rw [w624338] at this; exact_mod_cast this
  have hvp : v (P.p l : w687479) < 1 := hA.v830823 (P.lt l)
  have w746267 : β (P.p l : w687479) < 1 := by
    have := hvp; rw [w624338] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.v815630 a)
  have w739387 : ∀ c, ∀ ρ > 0, ∀ μ, v930162 β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.v542217 F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap w687479 K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := w147088 K X s b hP.branch v β N w573381 w795580 c ρ hρ μ hD
    obtain ⟨θ, w965683, w257143, w594300, w437934⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, w965683, ?_, fun w hw j => w594300 w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 w257143
      rwa [w974297, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := w437934 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [w974297, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have w503105 := w390048 w hw
    rw [← w573381]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) w573381 w795580 w974297 hp0 hvp (by omega)
      (((w204204 K X).1 g w hgen hg w503105).2 _ (h1 w w503105).1) (h1 w w503105).1 (fun j c ρ hρ μ hD => ?_) (hCA w w503105)
    obtain ⟨θ, w965683, w663229, w594300, -⟩ := w739387 c ρ hρ μ hD
    exact w269476.low w965683 hρ w663229 (w594300 w w503105 j)
  · obtain ⟨θ, w965683, w663229, w594300, -⟩ := w739387 c ρ hρ μ hD
    exact w269476.low w965683 hρ w663229 (w594300 w (w390048 w hw) j)
  · have hR := w489504 F K n C X s N b β (P.p l) T i hP hp0 w746267
    refine ⟨hR.toFinset, fun ρ hρ w064593 μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.v542217 F φ} ∉ T := fun h => w064593 (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, w965683, w663229, w594300, w437934⟩ := w739387 (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := w437934 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have w503105 := w390048 w hw
    obtain ⟨a, ha⟩ := h3 w w503105 j
    obtain ⟨a', ha'⟩ := h3 w w503105 j'
    exact hW K X s b hP.branch β N w w795580 w621846 (b i) ρ hρ μ hD θ (G w j) (G w j') a a' w965683 w663229
      (w594300 w w503105 j) (w594300 w w503105 j') ha ha'

end w439130.w893729.v010040
