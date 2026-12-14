module

public import P.M60054

@[expose] public section

namespace w387988.w593100

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

def w326254 : ℕ := 2 ^ 51

def w719786 : ℕ := 2 ^ 62

def w204826 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹ ≤ 25

def w214616 (C : ℕ) : Prop :=
  ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def w466027 : Prop := w204826 → w214616 w326254

def w584959 (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p →
      1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖w546650 W p T‖

def w174048 : Prop :=
  w778656 → w593398 → w214616 w326254 → w023566 →
    w584959 w719786

def w674871 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : w316265 W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = w546650 (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ (w420111 W)‖ * ‖σ ρ‖

def w105284 : Prop :=
  w617619 → ∀ C : ℕ, w584959 C → w674871 C

def w183100 (B C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, w005837 p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ (B : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      w280357 j ≤ 2 / (p + 1) * ht j + C

def w112645 : Prop := w043450 → w183100 w719786 w452801

def w515266 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), w698702 v j < 0 → (p : ℤ) ∣ w698702 v j ∨
      -((p : ℤ) ^ 2 - 1) * w698702 v j ≤ 12 * w698702 v (p : F)) →
      w280357 j ≤ 1 / p * ht j + C

def w921356 : Prop := w043450 → w515266 w452801

def w299988 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : w316265 W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, w465311 W σ T ∈ AddSubgroup.zmultiples T) →
      w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + C

def w997772 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : w316265 W, p • T = 0 → w465311 W σ T = T) →
      w280357 (w420111 W) ≤ 1 / p * ht (w420111 W) + C

def w752212 : Prop :=
  w512045 → w956198 → w293809 → w912795 →
    ∀ C : ℕ, w299988 C → w997772 C → w239272 C

def w210405 : Prop :=
  w239272 w452801 → w862766 → ∀ A : ℕ → ℕ → ℕ,
    (∀ d, w674443 d (1 / 3600) (A d 3599)) → w453497 (w809979 A)

def w483412 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, w453497 (w809979 A) → w627834 (w092971 A)

def w525590 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (H : ℕ) (x : F), ht x ≤ H →
    w166365 (finrank ℚ F) (w999382 (finrank ℚ F) H) x

def w548082 : Prop := w043450 → w525590

def w470535 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (d c : ℕ),
    {x : F | w166365 d c x}.encard ≤ w576438 d c

def w620230 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → w737083 v W → v.valuation F W.Δ = 1 ∨ v.valuation F W.c₄ = 1 → v405730 v W ≤ 1

def w707224 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → w824604 (W.baseChange ℚ) = 0

def w233805 : Prop := w620230 → w707224

def w217480 : Prop :=
  w707224 → ∀ B : ℕ → ℕ, w453497 B → w000632 (3 ^ B 1)

def w544893 : Prop :=
  ∀ M : ℕ, w000632 M → w371115 (M + 1)

def w846288 : Prop :=
  w192177 → w239272 w452801 → ∀ k : ℕ, 1 ≤ k → w716492 (1 / 83) k →
    w371115 (w813073 k + 1)

end w387988.w593100
