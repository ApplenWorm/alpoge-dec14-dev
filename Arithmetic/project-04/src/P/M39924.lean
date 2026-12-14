module
public import P.M94702
public import P.M25666
public import P.M35681

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

def w472721 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → w182528 W →
    p.Prime → B (finrank ℚ F) < p → w763110 W p

def w873721 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (T : w316265 W) (m : ℕ),
    W.Δ ≠ 0 → w182528 W → finrank ℚ F ≤ m → (∀ σ, w465311 W σ T ∈ AddSubgroup.zmultiples T) →
      addOrderOf T ≤ B m

def w146552 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  W.Δ ≠ 0 ∧ w182528 W ∧ IntermediateField.adjoin ℚ {w420111 W} = ⊤ ∧ w158996 W p

def w418330 : Prop :=
  ∀ B, w873721 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ),
    W.Δ ≠ 0 → w182528 W → p.Prime → 5 ≤ p → 2 * finrank ℚ F < p → B (60 * finrank ℚ F ^ 2) < p →
    ¬ w763110 W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (V : WeierstrassCurve K),
      finrank ℚ K ≤ finrank ℚ F ∧ w146552 V p

def w129082 : Prop :=
  w293809 → w954536 → w912795 → w634010 → w418330

def w118550 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤
    finrank ℚ F * log (w856042 (discr F).natAbs) + (finrank ℚ F : ℝ) ^ 2 * log (finrank ℚ F)

def w296472 : Prop :=
  ∀ B, w873721 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ),
    w146552 W p → p.Prime → finrank ℚ F ≤ d → 10 ^ 40 ≤ p → 6 * d < p → 1000 * B (60 * d ^ 2) < p →
      log (w856042 (discr F).natAbs) ≤ log (6 * p) + d * w280357 (w420111 W) + 2 * d ^ 2 * log p +
        10 ^ 33 * d ^ 6 * (ht (w420111 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)

def w208810 : Prop :=
  w418330 → w118550 → w296472 → w319051 → w249816 →
    w083005 (10 ^ 700) 120 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
      w158996 W p →
        ¬ w763110 W p ∧ w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + 80) →
    ∀ A B : ℕ → ℕ, Monotone A → (∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ w588642 d (1 / 6) (A d)) → w873721 B →
      w472721 fun d => 1000 * B (60 * d ^ 2) + A d ^ 600

variable {p : ℕ} [Fact p.Prime]

def w081896 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ) : Prop :=
  ∀ X, w891620 X τ₁ τ₂ → w472901 ψ X → X.map ((↑) : ℤ → ZMod p) = 0

def w775361 (t : ZMod p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop :=
  ∀ ψ ψ' τ₁ τ₂, ψ.det = t → ψ'.det = t → w081896 ψ τ₁ τ₂ →
    analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂ ≠ ⊤ ∧
      analyticOrderAt (fun z => R ψ τ₁ (ofComplex z)) τ₂ ≤ analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂

def w600639 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 1000 ≤ p → t ≠ 0 →
    ∃ N A r b β n m R, w076961 t N A r b β n m R ∧ w775361 t R

def w227687 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (τ : Fin 2 → ℍ)
    (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ), 10 ^ 40 ≤ p →
    (∀ i, ι (j i) = w949631 (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = w709496 k p v (τ i)) →
    j 0 ≠ j 1 → ψ.det ≠ 0 → w081896 ψ (τ 0) (τ 1) →
    (∀ w ∈ Z, w698702 w (6 * p : L) = 0 ∧ 0 ≤ w698702 w (j 0) ∧ 0 < g w ∧ g w ≤ w698702 w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < w698702 w (j 0 - c) → g w ≤ w698702 w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) →
      (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        4 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3)

def w220962 : Prop := w600639 → w227687

def w503992 (α : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop := ∃ c : ZMod p, α = c • 1

def w048152 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (d : ℕ), w903213 J → 5 ≤ p → 6 * d < p →
    (∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K)) ∧
    ∃ Φ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)), Φ.card ≤ 6 * d ^ 2 + 2 ∧
      (∀ φ ∈ Φ, φ.det ≠ 0 ∧ φ.trace ≠ 0 ∧ ¬ w503992 φ) ∧
      ∀ (α : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ), α.det ≠ 0 → α * J = J * α ∨ α * J = -(J * α) →
        ¬ w503992 α → 1 ≤ m → m ≤ d → w503992 (α ^ (6 * m)) → ∃ φ ∈ Φ, (α.adjugate * φ).trace = 0

structure Frame {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  J : (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  w196243 : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : IsPrimitiveRoot ζ p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = w949631 (τ a)
  w766872 : ∀ a k v, ι (ξ a k v) = w709496 k p v (τ a)
  w933886 : ∀ a, w903213 (J a)
  w929870 : ∀ (s : L ≃ₐ[ℚ] L) a k v, s (ξ a k v) = ξ ((s : L →+* L).comp a) k ((S s a).mulVec v)
  det : ∀ (s : L ≃ₐ[ℚ] L) a, s ζ = ζ ^ (S s a).det.val
  w347741 : ∀ (s : L ≃ₐ[ℚ] L) a, S s a * J a = J ((s : L →+* L).comp a) * S s a ∨
    S s a * J a = -(J ((s : L →+* L).comp a) * S s a)

def w540610 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], 1000 ≤ p →
    w146552 W p → ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (Frame W p L)

def w140468 : Prop :=
  ∀ B, w873721 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ)
    [Fact p.Prime] (L : Type) [Field L] [NumberField L] (f : Frame W p L) (a b : F →+* L),
    w146552 W p → finrank ℚ F ≤ d → 1000 ≤ p → 1000 * B (60 * d ^ 2) < p → a ≠ b →
    (∃ X, w891620 X (f.τ a) (f.τ b)) → ∃ (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
      (M : ℕ), Y = X₀.map ((↑) : ℤ → ZMod p) ∧ (∀ X, w891620 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) ∧
      Y.det ≠ 0 ∧ (Y * f.J a = f.J b * Y ∨ Y * f.J a = -(f.J b * Y)) ∧ 0 < M ∧ M ≤ p ^ 2 ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), w698702 w (6 * p * M : L) = 0 →
        0 ≤ w698702 w (a (w420111 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ¬ w503992 (Y.adjugate * f.S s a) ∧
          ∃ m, 1 ≤ m ∧ m ≤ d ∧ w503992 ((Y.adjugate * f.S s a) ^ (6 * m))

def w813638 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)), Nonempty (F →+* L) → l.Prime → (l : ℤ) ∣ discr F →
    w.valuation L (l : L) < 1 → ∃ (s : L ≃ₐ[ℚ] L) (a : F →+* L),
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a ≠ a

def w796750 : Prop :=
  w540610 → w813638 → w140468 → w048152 → w227687 → w296472

end w387988.v622112
