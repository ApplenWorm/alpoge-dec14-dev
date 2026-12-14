module
public import P.M10717

@[expose] public section

namespace w387988.w875162.w947916

open w351061 Real Module NumberField
open scoped Classical

def w923474 {K : Type} [Field K] (c₄ c₆ : K) : WeierstrassCurve K := ⟨0, 0, 0, -27 * c₄, -54 * c₆⟩

def w554656 : Prop :=
  ∀ (L : IntermediateField ℚ v864631) [NumberField L] (x : L),
    Real.log (max 1 ‖((x : v864631) : ℂ)‖) ≤ finrank ℚ L * ht x

def w978184 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (α : ι → K) (P : MvPolynomial ι ℤ),
    Height.logHeight₁ (MvPolynomial.aeval α P) ≤
      finrank ℚ K * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * Height.logHeight (fun i : Option ι => i.elim 1 α)

def w132590 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (x : ι → K) (c : K) (N : ℕ) (C : ℝ),
    1 ≤ N → 1 ≤ C → (∀ (v : InfinitePlace K) (i : ι), v (x i) ≤ C * N ^ 3 * max 1 (v c) ^ 2) →
    (∀ (v : FinitePlace K) (i : ι), v (x i) ≤ (v (N : K))⁻¹ ^ 3 * max 1 (v c) ^ 2) →
      Height.logHeight (fun i : Option ι => i.elim 1 x) ≤
        finrank ℚ K * (Real.log C + 6 * Real.log N) + 2 * Height.logHeight₁ c

def w783958 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (c₄ c₆ x y : K) (m : ℕ) (h),
    IsNonarchimedean v → c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (w923474 c₄ c₆).toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ max 1 (v c₄)

def w255589 : Prop := w014913 → w783958

def w778470 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ) (n : ℕ), Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 → z ∉ Λ.lattice →
    (n : ℂ) * z ∈ Λ.lattice → ∃ h, n • (.some (Λ.weierstrassP z) (Λ.derivWeierstrassP z / 2) h :
      (w923474 (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Point) = 0

def w242665 : Prop := w113605 → w778470

def w189614 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ v864631) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → w857836 L j Λ A →
    ∃ (M : IntermediateField ℚ v864631) (_ : NumberField M) (c₄ c₆ : M), L ≤ M ∧
      ((c₄ : v864631) : ℂ) = Λ.g₂ / 108 ∧ ((c₆ : v864631) : ℂ) = Λ.g₃ / 216 ∧
      ∀ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), w734033 Λ h a ∉ Λ.lattice →
        ∃ (x y : M) (hP : (w923474 c₄ c₆).toAffine.Nonsingular x y),
          ((x : v864631) : ℂ) = Λ.weierstrassP (w734033 Λ h a) ∧
          ((y : v864631) : ℂ) = Λ.derivWeierstrassP (w734033 Λ h a) / 2 ∧
          (2 * p) • (.some x y hP : (w923474 c₄ c₆).toAffine.Point) = 0

def w988714 : Prop := w778470 → w189614

def w266523 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ v864631) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → w857836 L j Λ A →
    ∃ (M : IntermediateField ℚ v864631) (_ : NumberField M) (c : M) (β : Finset M), L ≤ M ∧
      ((c : v864631) : ℂ) = Λ.g₂ / 108 ∧
      (∀ w : ℂ, (w = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
        w = Λ.weierstrassP (w734033 Λ h a) ∨ w = Λ.derivWeierstrassP (w734033 Λ h a)) →
          ∃ b ∈ β, ((b : v864631) : ℂ) = w) ∧
      (∀ b ∈ β, ∀ v : InfinitePlace M, v b ≤ 10 ^ 16 * (2 * p) ^ 3 * max 1 (v c) ^ 2) ∧
      ∀ b ∈ β, ∀ v : FinitePlace M, v b ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 * max 1 (v c) ^ 2

def w436340 : Prop :=
  w189614 → w783958 → w818110 → w266523

def w625776 : Prop :=
  ∀ Λ : PeriodPair,
    (6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2) * (6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2) *
      (6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2) = -(Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2) / 2

def w194878 : Prop := w113605 → w625776

def w750601 : Prop :=
  ∀ Λ : PeriodPair, w707386 Λ → Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ 100 + 2 * Real.log (1 + ‖Λ.g₂‖) ∧ ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ)

def w466665 : Prop :=
  w023566 → w414399 → w818110 → w778470 → w625776 →
    w750601

def w419414 : Prop :=
  w554656 → w978184 → w132590 → w266523 → w750601 →
    w252001

end w387988.w875162.w947916
