module
public import P.M22568

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

section NumberField

variable {F : Type} [Field F] [NumberField F]

abbrev w316265 (W : WeierstrassCurve F) : Type :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def w465311 (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    w316265 W →+ w316265 W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def w900482 (W : WeierstrassCurve F) (p : ℕ) (e : (Fin 2 → ZMod p) →+ w316265 W) : Prop :=
  Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def w763110 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, w900482 W p e ∧ ∀ g : SL(2, ZMod p), ∃ σ, ∀ v,
    w465311 W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

noncomputable def w280357 (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def w824604 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v405730 v W = 2), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

end NumberField

def w389638 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    3 ≤ p → ¬ w763110 W p → w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + C

def w188678 : Prop :=
  ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ w763110 W p →
      ht (w420111 W) ≤ 85 * w824604 W + A * (1 + log |(discr F : ℝ)|)

def w324955 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 ∧ j = w420111 W ∧ (∀ v ∉ S, v405730 v W ≤ 1) ∧
      p.Prime ∧ 13 ≤ p ∧ ¬ w763110 W p}.Finite

def w945359 : Prop := v419420 → w188678 ∧ w324955

noncomputable def w546650 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (∏ k ∈ Finset.Ico 1 p, w526547 W ((k • T).xRep 0)) ^ 2 / W.Δ ^ (p - 1)

def w954536 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ P, P ≠ 0 →
      (e P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r

noncomputable def w824528 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) : ℝ := max (min (v (P.xRep 0)) 1) √(v W.b₈)

def w689465 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : Prop :=
  v W.b₂ = 1 ∧ v W.b₄ ≤ v W.b₈ ∧ v W.b₆ ≤ v W.b₈ ∧ v W.b₈ < 1 ∧ W.b₈ ≠ 0

def w419614 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    w689465 v W → ∀ (P Q : W.toAffine.Point) (s t : ℝ), s = w824528 v W P →
      t = w824528 v W Q → ({w824528 v W (P + Q), w824528 v W (P - Q)} : Multiset ℝ) =
        {min s t / max s t, max (s * t) (v W.b₈ / (s * t))}

def w867686 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    w689465 v W → ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      1 ≤ v (w546650 W p T) * v W.b₈ ^ (p - 1) ∨ v (w546650 W p T) ^ p = v W.b₈ ^ (p - 1)

def w196940 : Prop := w419614 → w867686

def w539547 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    W.Δ ≠ 0 → v W.b₂ ≤ 1 → v W.b₄ ≤ 1 → v W.b₆ ≤ 1 → v W.b₈ ≤ 1 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      v W.Δ ^ (p - 1) ≤ v (w546650 W p T)

def w959810 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p → w546650 W p T ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L),
        (0 ≤ w698702 w (w420111 W) → w698702 w (w546650 W p T) ≤ 12 * (p - 1) * w698702 w (6 : L)) ∧
        (w698702 w (w420111 W) < 0 → w698702 w (w546650 W p T) ≤ (p - 1) * w698702 w (w420111 W) ∨
          p * w698702 w (w546650 W p T) = -(p - 1) * w698702 w (w420111 W))

def w659899 : Prop := w954536 → w867686 → w539547 → w959810

def w113605 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), w266749 W L →
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12

def w308234 : Prop := w513139 → w113605

def w281037 : Prop :=
  ∀ (L L' : PeriodPair) (s : Finset ℂ), L.lattice ≤ L'.lattice → Even s.card →
    (∀ t ∈ s, t ∈ L'.lattice ∧ t ∉ L.lattice) → (∀ t ∈ s, ∀ t' ∈ s, t - t' ∈ L.lattice → t = t') →
    (∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s, z - t ∈ L.lattice) →
      (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) * (∏ t ∈ s, L.derivWeierstrassP t) ^ 4 =
        (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ^ (s.card + 1)

def w093297 : Prop := w513139 → w281037

def w158679 : Prop :=
  ∃ C : ℝ, ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def w596839 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℂ) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ T : W.toAffine.Point, addOrderOf T = p →
      1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖w546650 W p T‖) ∧
    ∃ s : Finset W.toAffine.Point, (∀ T, T ∈ s ↔ addOrderOf T = p) ∧ s.card = p ^ 2 - 1 ∧
      (p : ℂ) ^ (12 * (p - 1)) * ∏ T ∈ s, w546650 W p T = 1

def w361746 : Prop :=
  w778656 → w113605 → w281037 → w158679 → w023566 →
    w596839

def w293809 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ e, w900482 W p e ∧ (p : AlgebraicClosure F) ^ (12 * (p - 1)) *
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), w546650 _ p (e v) = 1

def w434663 : Prop := w596839 → w293809

def w912795 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), p ∣ Nat.card G →
    (∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : ZMod p,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) ∨
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G

def w418171 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : w316265 W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, w465311 W σ T ∈ AddSubgroup.zmultiples T) →
      w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + C

def w842658 : Prop := w959810 → w596839 → w418171

def w276770 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : w316265 W, p • T = 0 → w465311 W σ T = T) →
      w280357 (w420111 W) ≤ 1 / p * ht (w420111 W) + C

def w841090 : Prop := w959810 → w293809 → w276770

def w352285 : Prop :=
  w293809 → w912795 → w418171 → w276770 → w389638

def w862766 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    w372971 W ≤ w280357 (w420111 W) + 2 * w824604 W ∧ 0 ≤ w824604 W

def w666607 : Prop :=
  w389638 → w862766 → w539451 → w188678 ∧ w324955

def w691631 : Prop :=
  ∃ N₁ : ℕ, ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ w445573 W →
    p.Prime → 13 ≤ p → w763110 (W.baseChange ℚ) p

def w047325 : Prop := w389638 → w713410 → w691631

def w152307 : Prop := w705132 → w691631

end w387988
