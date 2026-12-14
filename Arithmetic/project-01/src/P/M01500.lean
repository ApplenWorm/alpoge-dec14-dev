import P.M92201

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 MvPolynomial NumberField v896959

def w302264 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, w281795 F * N w ≤ w u ∧ w u ≤ 3 * w281795 F * N w

def w589692 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ w961176 (u * v) (Real.exp (w370835 u))

def w646504 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ w281795 F * c → w961176 x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * w281795 F * c ∧
    Real.log (w281795 F * c) ≤ w370835 x ∧ w370835 x ≤ Real.log (3 * w281795 F * c)

def w066695 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ w370835 u ≤ w370835 U ∧
    w168457 U ≤ w168457 u + Real.log (9 * w281795 F) ∧ w168457 V ≤ w168457 u + Real.log (9 * w281795 F) ∧
    w168457 M ≤ Real.log (9 * w281795 F ^ 2) ∧ w370835 M ≤ Real.log (9 * w281795 F ^ 2)

def w674572 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    v088870 (w096240 B k) F ≤ J →
    2 ≤ w281795 F ∧ 0 < J ∧ v088870 (B (w368313 k)) F ≤ 2 * J ∧
    (B (w368313 k) : ℝ) * Real.log (9 * w281795 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * w281795 F ^ 2) ≤ J ∧ Real.log (9 * w281795 F) ≤ J / 4

end w439130.w906888.w735106.v105787
