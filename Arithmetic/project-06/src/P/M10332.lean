module

public import P.M92196

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def w503402 {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  (x * y) ^ 2 - W.b₄ * (x * y) - W.b₆ * (x + y) - W.b₈

def w492275 {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K) : K :=
  2 * (x + y) * (x * y) + W.b₂ * (x * y) + W.b₄ * (x + y) + W.b₆

def w134413 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    ∀ (P Q : W.toAffine.Point), P ≠ 0 → Q ≠ 0 → ∀ s t u a b : ℝ,
      s = v (w503402 W (P.xRep 0) (Q.xRep 0)) → t = v (w492275 W (P.xRep 0) (Q.xRep 0)) →
      u = v (P.xRep 0 - Q.xRep 0) ^ 2 → a = v ((P + Q).xRep 0) → b = v ((P - Q).xRep 0) →
        (∀ r : ℝ, 0 < r → 0 < u → s = r ^ 2 * u → t ≤ r * u → a = r ∧ b = r) ∧
        (∀ r : ℝ, 0 < r → 0 < u → s ≤ r ^ 2 * u → t ≤ r * u → a ≤ r ∧ b ≤ r) ∧
        (0 < u → s * u < t ^ 2 → ({a, b} : Multiset ℝ) = {t / u, s / t}) ∧
        (u = 0 → 0 < t → ({a, b} : Multiset ℝ) = {1, s / t}) ∧
        (0 < s → t ≤ s → u ≤ s → 1 ≤ a ∧ 1 ≤ b)

def w879016 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K)
    (P Q : W.toAffine.Point) : Prop :=
  ({w824528 v W (P + Q), w824528 v W (P - Q)} : Multiset ℝ) =
    {min (w824528 v W P) (w824528 v W Q) / max (w824528 v W P) (w824528 v W Q),
      max (w824528 v W P * w824528 v W Q)
        (v W.b₈ / (w824528 v W P * w824528 v W Q))}

def w488583 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    w689465 v W → ∀ P Q : W.toAffine.Point, 1 ≤ v (P.xRep 0) → v (Q.xRep 0) < 1 →
      w879016 v W P Q

def w301441 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    w689465 v W → ∀ P Q : W.toAffine.Point, v (P.xRep 0) < 1 → v (Q.xRep 0) ≤ √(v W.b₈) →
      w879016 v W P Q

def w770007 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K), IsNonarchimedean v →
    w689465 v W → ∀ P Q : W.toAffine.Point, √(v W.b₈) < v (Q.xRep 0) →
      v (Q.xRep 0) ≤ v (P.xRep 0) → v (P.xRep 0) < 1 → w879016 v W P Q

def w714342 : Prop := w134413 → w488583

def w209791 : Prop := w134413 → w301441

def w498718 : Prop := w134413 → w770007

def w493076 : Prop := w488583 → w301441 → w770007 → w419614

def w436473 : Prop :=
  ∀ (n : ℝ) (p : ℕ) (i : ℕ → ℝ), 0 < n → p.Prime → 3 ≤ p → i 0 = 0 → i p = 0 → 0 ≤ i 1 →
    i 1 ≤ n / 2 → (∀ k, ({i (k + 2), i k} : Multiset ℝ) =
      {|i (k + 1) - i 1|, min (i (k + 1) + i 1) (n - (i (k + 1) + i 1))}) →
      (∀ k, i k = 0) ∨ ((∀ k ∈ Finset.Ico 1 p, 0 < i k ∧ i k < n / 2) ∧
        4 * p * ∑ k ∈ Finset.Ico 1 p, i k = ((p : ℝ) ^ 2 - 1) * n)

def w918043 : Prop :=
  ∀ (β : ℝ) (p : ℕ) (f : ℕ → ℝ), 0 < β → β < 1 → p.Prime → 3 ≤ p → f 0 = 1 → f p = 1 →
    (∀ k, √β ≤ f k ∧ f k ≤ 1) → (∀ k, ({f (k + 2), f k} : Multiset ℝ) =
      {min (f (k + 1)) (f 1) / max (f (k + 1)) (f 1),
        max (f (k + 1) * f 1) (β / (f (k + 1) * f 1))}) →
      (∀ k, f k = 1) ∨ ((∀ k ∈ Finset.Ico 1 p, √β < f k ∧ f k < 1) ∧
        (∏ k ∈ Finset.Ico 1 p, f k) ^ (4 * p) = β ^ (p ^ 2 - 1))

def w971590 : Prop := w436473 → w918043

def w949548 : Prop := w419614 → w918043 → w867686

def w617619 : Prop :=
  ∀ (F K K' : Type) [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    (W : WeierstrassCurve F) (f : K →ₐ[F] K') (p : ℕ) (T : (W.baseChange K).toAffine.Point),
      w546650 (W.baseChange K') p (Affine.Point.map (W' := W) f T) =
        f (w546650 (W.baseChange K) p T)

def w674825 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (C : VariableChange K),
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point, ∀ (p : ℕ) (T : (C • W).toAffine.Point),
      p.Prime → addOrderOf T = p → w546650 W p (e T) = w546650 (C • W) p T

def w321144 : Prop := w954536 → w674825

def w762335 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K), IsNonarchimedean v → W.Δ ≠ 0 →
    ∀ (p : ℕ) (T : W.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
      (v (w420111 W) ≤ 1 → v 6 ^ (12 * (p - 1)) ≤ v (w546650 W p T)) ∧
      (1 < v (w420111 W) → v (w420111 W) ^ (p - 1) ≤ v (w546650 W p T) ∨
        v (w546650 W p T) ^ p * v (w420111 W) ^ (p - 1) = 1)

def w138197 : Prop := w674825 → w867686 → w539547 → w762335

def w246674 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ) (q : ℝ), IsNonarchimedean v ∧ 1 < q ∧
      ∀ x : F, x ≠ 0 → v (algebraMap F (AlgebraicClosure F) x) = q ^ (-w698702 w x)

def w005837 {F : Type} [Field F] [NumberField F] (p : ℕ) (j ρ : F)
    (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  (0 ≤ w698702 w j → w698702 w ρ ≤ 12 * (p - 1) * w698702 w (6 : F)) ∧
  (w698702 w j < 0 → w698702 w ρ ≤ (p - 1) * w698702 w j ∨ p * w698702 w ρ = -(p - 1) * w698702 w j)

def w267284 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : w316265 W)
    (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = w546650 (W.baseChange (AlgebraicClosure F)) p T →
      ρ ≠ 0 ∧ ∀ w, w005837 p (w420111 W) ρ w

def w583139 : Prop := w246674 → w539547 → w762335 → w267284

def w444143 : Prop := w617619 → w267284 → w959810

end w387988
