module
public import P.M41154

@[expose] public section

namespace w439130.v262029.v131027

open w351061 w387988 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def w531531 {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), w556194 (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * w242384 ρ J (w349535 κ s τ) x

def w624464 : Prop :=
  w258239 → w087692 → w086403 → w726007 → w308295 →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), W.Δ ≠ 0 → w336002 ≤ p →
    2 * finrank ℚ F + 1 < p → w158996 W p → w629690 p n s k → w787283 n κ → w106290 ρ →
      ht (w420111 W) ≤ log p ^ 21 ∨ ∃ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), τ ∈ ModularGroup.fd ∧
        w556194 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ ∧
        ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), w903213 J → w242384 ρ J (w453003 κ τ) ≠ 0

def w412279 : Prop :=
  w956258 → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → w629690 p n s k → w787283 n κ → w106290 ρ →
    w556194 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → w158996 W p →
      ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
        (w699161 : L →+* ℂ) (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧ w903213 J ∧
        (∀ a : F, w699161 (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, w699161 (z x) = μ ^ k * w242384 ρ J (w349535 κ s τ) x

def w134296 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → w629690 p n s k →
    w787283 n κ → w106290 ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * w242384 ρ J (w453003 κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ w012249 p

def w162425 : Prop := w308295 → w991238 → w134296

def w076248 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    w629690 p n s k → w787283 n κ → w106290 ρ → IsCyclotomicExtension {p} F L →
    w531531 W p s k κ ρ J z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (w698702 w (algebraMap F L (w420111 W))) - 144 * w698702 w (p : L) ≤
        w698702 w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def w429197 : Prop := w116401 → w134296 → w076248

def w329839 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), w106290 ρ →
    ∀ (σ : ℂ ≃+* ℂ) (g : SL(2, ZMod p)) (x y : ZMod p), ‖σ (ρ g x y)‖ ≤ 1

def w485058 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ), (∀ v, κ v ^ 2 ≤ 1) → τ ∈ ModularGroup.fd →
    ‖ModularForm.eta τ‖ ≤ 2 ∧ ∀ x : Fin 3 → ZMod p, ‖w453003 κ τ x‖ ≤ 1000 * (p : ℝ) ^ 2

def w885571 : Prop :=
  ∀ τ : ℍ, τ ∈ ModularGroup.fd → 1 / 1000 ≤ max ‖ModularForm.discriminant τ‖ (‖ModularForm.E₄ τ‖ ^ 3)

def w721293 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    w336002 ≤ p → w629690 p n s k → w787283 n κ → w106290 ρ → w531531 W p s k κ ρ J z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (w420111 W))‖ ^ 3

def w705231 : Prop :=
  w308295 → v287046 → w726007 → w991238 → w011431 → w329839 →
    w485058 → w885571 → w721293

def w306997 : Prop :=
  w624464 → w412279 → w429197 → w705231 → w162425 →
    w198380 → w011431 → w329839 → w485058 → w885571 →
      w223695

end w439130.v262029.v131027
