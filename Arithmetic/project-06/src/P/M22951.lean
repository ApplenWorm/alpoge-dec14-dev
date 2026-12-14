module
public import P.M31420

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def w854032 : ℕ := 2 ^ 2 ^ 2170

def w647633 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    w854032 ≤ p → 120 * finrank ℚ F + 1 < p → ¬ w763110 W p →
      ht (w420111 W) ≤ log p ^ 21 ∨ w647290 (w420111 W / 1728) ≤ 47 / 48 * ht (w420111 W) + log p ^ 4

def w197177 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → w182528 W →
    p.Prime → ¬ w763110 W p → (p : ℝ) ≤ c * (finrank ℚ F + ht (w420111 W)) ^ γ

def w870171 : Prop :=
  ∀ (c γ d : ℕ) (A : ℝ), w197177 c γ → w588642 d (1 / 100) A →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (W : WeierstrassCurve F) (p : ℕ),
      W.Δ ≠ 0 → w182528 W → p.Prime → ¬ w763110 W p →
        (p : ℝ) ≤ w854032 + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
          c * (2 * (d + 100 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ

def w636635 : Prop := w647633 → w870171

def w634010 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), 5 ≤ p → ¬ p ∣ Nat.card G →
    (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ J.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) ∨
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p))

noncomputable def w213862 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
    (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄)) ^ 3 * w546650 W p T / W.Δ

def w845404 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ht (w213862 W p T) ≤ ht (w420111 W) + 100 * log p

def w650034 {K : Type} [Field K] (j₀ u : K) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ coeff 1 φ = u ∧ ∀ x y : K⟦X⟧, x = C j₀ + X → y = C j₀ + φ →
    (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
      derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

def w328202 : Prop :=
  ∀ j₀ : ℤ, j₀ = 0 ∨ j₀ = 1728 → ∃ P : ℕ → Polynomial ℤ, (∀ n, (P n).natDegree ≤ n ∧
    ∀ i, ((P n).coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n)) ∧
    ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 → (w650034 (j₀ : K) u φ ↔
      ∀ n, ((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))

def w057407 {K : Type} [Field K] (p : ℕ) (j₀ : ℤ) (u : K) : Prop :=
  ∃ (a b : ℤ) (θ : K), (j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p ∧ u * p ^ 2 = (a + b * θ) ^ 4) ∨
    (j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p ∧ u * p ^ 3 = (a + b * θ) ^ 6)

def w616529 : Prop :=
  ∀ (p : ℕ) (j₀ : ℤ) (u : ℂ) (φ : ℂ⟦X⟧) (A : MvPolynomial (Fin 2) ℂ), p.Prime → 5 ≤ p →
    w057407 p j₀ u → w650034 (j₀ : ℂ) u φ → A ≠ 0 → A.degreeOf 1 ≤ p →
      MvPolynomial.aeval ![C (j₀ : ℂ) + X, C (j₀ : ℂ) + φ] A ≠ 0

def w218211 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) (δ : ℕ),
    j₀ = 0 ∨ j₀ = 1728 → u ≠ 0 → w650034 (j₀ : K) u φ → Irreducible A → (∀ i, A.degreeOf i ≤ δ) →
    (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] A →
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] A = 0

def w908950 {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

def w548279 {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F)
    (p : ℕ) (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  w.valuation L (6 * p : L) = 1 ∧ w.valuation L (algebraMap F L (W.c₄ ^ 3 / W.Δ)) ≤ 1 ∧
    ∃ σ : L ≃ₐ[F] L, w908950 w σ ∧
      Affine.Point.map (W' := W) (σ : L →ₐ[F] L) T ∈ AddSubgroup.zmultiples T ∧
      ∃ S : (W.baseChange L).toAffine.Point, p • S = 0 ∧
        (Affine.Point.map (W' := W) (σ : L →ₐ[F] L) S).xRep ≠ S.xRep

def w124045 : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) (ξ : L), W.Δ ≠ 0 → p.Prime →
    5 ≤ p → addOrderOf T = p → IsPrimitiveRoot ξ 12 → w548279 W p T w →
      ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), w057407 p j₀ u ∧ w650034 (j₀ : L) u φ ∧
        w.valuation L (w420111 (W.baseChange L) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (w213862 (W.baseChange L) p T - j₀ -
            (trunc μ φ).eval (w420111 (W.baseChange L) - j₀)) ≤
              w.valuation L (w420111 (W.baseChange L) - j₀) ^ μ

def w033629 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))), W.Δ ≠ 0 → p.Prime → w336002 ≤ p →
    addOrderOf T = p → (∀ w ∈ S, w548279 W p T w) → ht (w420111 W) ≤ log p ^ 3 ∨
      (∑ w ∈ S, (w698702 w (algebraMap F L (w420111 W * (w420111 W - 1728))) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (w420111 W) / 5000 + log p ^ 3

def w244841 : Prop :=
  w845404 → w328202 → w616529 → w218211 → w124045 → w033629

def w878901 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (W : WeierstrassCurve F) (p e : ℕ) (S : (W.baseChange L).toAffine.Point)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    e = 2 ∨ e = 3 → addOrderOf S = p → w.asIdeal.LiesOver v.asIdeal → v.valuation F (6 * p : F) = 1 →
    0 ≤ w698702 v (w420111 W) → ¬ (e : ℤ) ∣ w698702 v W.Δ → ∃ σ : L ≃ₐ[F] L, w908950 w σ ∧
      (Affine.Point.map (W' := W) (σ : L →ₐ[F] L) S).xRep ≠ S.xRep ∧
      ∀ R : (W.baseChange L).toAffine.Point, p • R = 0 →
        (Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) R).xRep = R.xRep

noncomputable def w299201 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p e : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (6 * p : F) = 1 ∧ 0 ≤ w698702 v (w420111 W) ∧
    ¬ (e : ℤ) ∣ w698702 v W.Δ), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w017667 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → W.c₄ ≠ 0 →
    W.c₆ ≠ 0 → p.Prime → 5 ≤ p →
      w647290 (w420111 W / 1728) ≤ 5 / 6 * ht (w420111 W) + w280357 (w420111 W) + w299201 W p 2 +
        w299201 W p 3 + 20 * log p ∧
      (w954865 W p 2 → w647290 (w420111 W / 1728) ≤
        23 / 24 * ht (w420111 W) + w280357 (w420111 W) + 40 * log p) ∧
      (w954865 W p 10 → w647290 (w420111 W / 1728) ≤
        23 / 24 * ht (w420111 W) + w280357 (w420111 W) + w299201 W p 3 + 40 * log p)

def w308041 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → w316265 W),
    W.Δ ≠ 0 → p.Prime → w336002 ≤ p → 2 * finrank ℚ F + 1 < p → (∀ i, addOrderOf (T i) = p) →
    T 1 ∉ AddSubgroup.zmultiples (T 0) →
    (∀ σ i, ∃ j, w465311 W σ (T i) ∈ AddSubgroup.zmultiples (T j)) →
      ht (w420111 W) ≤ log p ^ 21 ∨ w954865 W p (if p % 3 = 2 then 2 else 10)

def w249815 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ w316265 W) (G : Subgroup (GL (Fin 2) (ZMod p))), W.Δ ≠ 0 →
    w854032 ≤ p → 120 * finrank ℚ F + 1 < p → w900482 W p e →
    (∀ σ, ∃ g ∈ G, ∀ v, w465311 W σ (e v) = e (g.1 *ᵥ v)) →
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) →
    (∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))) →
      ht (w420111 W) ≤ log p ^ 21 ∨ w954865 W p (if p % 3 = 2 then 2 else 10)

def w348702 : Prop :=
  w293809 → w912795 → w634010 → w033629 → w878901 → w017667 →
    w308041 → w249815 → w339591 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ w763110 W p → w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + 80) →
      w647633

end w387988
