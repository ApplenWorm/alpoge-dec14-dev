module
public import P.M22951

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def w673314 {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  J.trace = 0 ∧ J.det ≠ 0 ∧ ∃ a : ZMod p, a ^ 2 + J.det = 0

noncomputable def w663149 (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨p, Nat.cast_pos.mpr (Fact.out : p.Prime).pos⟩

noncomputable def w570638 (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨(p : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)⟩

noncomputable def w285655 {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) : ℂ :=
  if a 0 = 0 then
    ModularForm.discriminant τ / ((p : ℂ) ^ 12 * ModularForm.discriminant (w663149 p • τ))
  else
    ModularForm.discriminant τ /
      ModularForm.discriminant (w570638 p • ((((a 1 / a 0).val : ℕ) : ℝ) +ᵥ τ))

def w352165 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → w316265 W) : Prop :=
  (∀ i, addOrderOf (T i) = p) ∧ T 1 ∉ AddSubgroup.zmultiples (T 0) ∧
    ∀ σ i, ∃ j, w465311 W σ (T i) ∈ AddSubgroup.zmultiples (T j)

def w808603 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → w316265 W) (x y : F) : Prop :=
  algebraMap F (AlgebraicClosure F) x = w546650 _ p (T 0) + w546650 _ p (T 1) ∧
    algebraMap F (AlgebraicClosure F) y = w546650 _ p (T 0) * w546650 _ p (T 1)

def w388223 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → w316265 W), W.Δ ≠ 0 → p.Prime → 5 ≤ p → w352165 W p T →
      ∃ x y : F, w808603 W p T x y

def w996462 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → w629690 p n s k →
    w787283 n κ → w106290 ρ → w556194 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ w316265 W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), w900482 W p e ∧ (∀ x, ι (f x) = μ ^ k * w349535 κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, w465311 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = w849359 ρ g (fun y => ι (f y)) x) ∧
        ∀ a, a ≠ 0 → ι (w546650 _ p (e a)) = w285655 τ a

def w396515 : Prop :=
  v287046 → w334250 → w308295 → w113605 → w293809 → w281037 →
    w996462

def w776447 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (T : Fin 2 → w316265 W), W.Δ ≠ 0 → w336002 ≤ p → w629690 p n s k →
    w787283 n κ → w106290 ρ → w352165 W p T →
      w954865 W p k ∨ ∀ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ),
        w556194 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
        ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p),
          c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧ b ᵥ* J = -c • b ∧
          ι (w546650 _ p (T 0)) = w285655 τ a ∧ ι (w546650 _ p (T 1)) = w285655 τ b ∧
          w242384 ρ J (w453003 κ τ) = 0

def w867697 : Prop :=
  w308295 → w116401 → v287046 → w726007 → w996462 → w776447

def w531076 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → w336002 ≤ p →
    w673314 J → J 1 0 ≠ 0 → s ⊆ w808351 J → s.Nonempty →
    (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) → V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) →
    Z.card ≤ 200 → (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def w459877 : Prop := w026628 → w531076

def w444259 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (F : Type) [Field F]
    [NumberField F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (x y : F)
    (w : HeightOneSpectrum (𝓞 F)), w336002 ≤ p → w629690 p n s k → w787283 n κ →
    w106290 ρ → W.Δ ≠ 0 → c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    w556194 (φ W.c₄) (φ W.c₆) τ μ → φ x = w285655 τ a + w285655 τ b →
    φ y = w285655 τ a * w285655 τ b → 1 < w.valuation F (w420111 W) → w.valuation F (p : F) = 1 →
    w.valuation F x < 1 → w.valuation F y < 1 → w242384 ρ J (w453003 κ τ) ≠ 0

def w906623 : Prop :=
  w531076 → w308295 → w116401 → w113605 → w281037 → w867686 →
    w444259

def w433608 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → w316265 W)
    (x y : F) (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → 2 * finrank ℚ F + 1 < p →
    w352165 W p T → w808603 W p T x y → 1 < w.valuation F (w420111 W) →
    w.valuation F (p : F) < 1 → -((p : ℤ) ^ 2 - 1) * w698702 w (w420111 W) ≤ 12 * w698702 w (p : F) ∨
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)

def w760418 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p)) (A B : ℕ) (s : ℤˣ),
    (∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) → Q ![0, 1] ≠ 0 → 1 ≤ A → A ≤ B →
    4 * B < p →
      (((((Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B) ×ˢ (Finset.Icc (-A : ℤ) A ×ˢ
        Finset.Icc (-B : ℤ) B)).filter fun z => Q ![z.1.1, z.1.2] = (s : ℤ) * Q ![z.2.1, z.2.2]).card : ℕ) : ℝ)
        ≤ 10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2

def w667824 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (τ : ℍ),
    w336002 ≤ p → n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → w787283 n κ → w106290 ρ →
    ρ (-1) * ρ (-1) = 1 → w849359 ρ (-1) (w453003 κ τ) = w453003 κ τ → c ≠ 0 → a ≠ 0 →
    b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b → a 0 ≠ 0 → b 0 ≠ 0 → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → w242384 ρ J (w453003 κ τ) ≠ 0

def w292920 : Prop :=
  w760418 → w170134 → w412508 → w667824

def w368432 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ), 5 ≤ p → τ ∈ ModularGroup.fd → w556194 c₄ c₆ τ μ →
    c₄ ^ 3 ≠ c₆ ^ 2 → ((p : ℝ) - 1) * (log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 10) ≤
      log ‖w285655 τ (![0, 1] : Fin 2 → ZMod p)‖ + 20 * log p

def w910097 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ) (a : Fin 2 → ZMod p), 5 ≤ p →
    τ ∈ ModularGroup.fd → w556194 c₄ c₆ τ μ → c₄ ^ 3 ≠ c₆ ^ 2 → a ≠ 0 →
      -log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 24 * log p - 1000 ≤ log ‖w285655 τ a‖

def w506683 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → w316265 W)
    (x y : F), W.Δ ≠ 0 → p.Prime → w336002 ≤ p → w352165 W p T →
    w808603 W p T x y →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (w420111 W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (w420111 W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * w698702 w (w420111 W) ≤ 12 * w698702 w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ (φ : F →+* ℂ) (r : ℂ), r ^ 2 - φ x * r + φ y = 0 →
      -log (max 1 ‖φ (w420111 W)‖) - 24 * log p - 1000 ≤ log ‖r‖) →
    (∀ φ : F →+* ℂ, log (max 1 ‖φ (w420111 W)‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ (w420111 W)‖) - 10) ≤ log ‖r‖ + 20 * log p) →
      ht (w420111 W) ≤ log p ^ 21

def w801446 : Prop := w959810 → w506683

def w190252 : Prop :=
  w447816 → w884543 → w308295 → w726007 → w388223 → w776447 →
    w444259 → w433608 → w667824 → w368432 →
    w910097 → w506683 → w308041

end w387988
