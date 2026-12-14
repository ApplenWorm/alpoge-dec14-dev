module
public import P.M66928

@[expose] public section

namespace w387988

open scoped Classical in
def w962163 (Z : (ℂ → ℂ) → Prop) (B : ℕ → ℝ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2)
    (w : ℤ) (σ : ℝ) (L : ℂ → ℂ), W.Δ ≠ 0 →
    (∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|) →
    Λ.g₂ = (W.c₄ : ℂ) / 12 → Λ.g₃ = (W.c₆ : ℂ) / 216 → 1 ≤ M →
    (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ)) →
    (w = 1 ∨ w = -1) → (∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ) →
    σ < 1 → DifferentiableOn ℂ L {s : ℂ | σ < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) → Z L → L 1 ≠ 0 →
      ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧ ∀ r : ℚ, L 1 = r * Ω →
        |(r.num : ℝ)| ≤ B (∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p)

open scoped Classical in
def w761620 (N₁ : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ →
    N₁ ≤ ∏ q ∈ W.Δ.natAbs.primeFactors, q → p.Prime → 13 ≤ p →
      ∃ e : (Fin 2 → ZMod p) →+ ((W.baseChange ℚ).baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
          ∃ σ : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ, ∀ v,
            WeierstrassCurve.Affine.Point.map (W' := W.baseChange ℚ) (S := ℚ)
              (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ).toRatAlgHom (e v) =
              e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def w741951 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w351061.w481361 ε K →
    w962163 (fun _ => True)
      (fun N => 10 ^ 15 * (13 + Real.log N) ^ 4 * (N : ℝ) ^ (1 / 4 : ℝ) * w707298 ε K N) ∧
    ∀ n : ℕ, w962163 (fun L => ∀ s : ℂ, 1 < s.re → L s ≠ 0) fun N => 10 ^ 15 *
      w482400 0 n * (13 + Real.log N) ^ 3 * (N : ℝ) ^ (1 / (n + 1) : ℝ) * w707298 ε K N

def w373239 : Prop := ∀ K : ℕ, 1 ≤ K → w351061.w481361 (1 / 500) K → w761620 (3 ^ 350 * K ^ 7)

open scoped Classical in
def w857646 (Z : (ℂ → ℂ) → Prop) (r : ℕ) (B : ℕ → ℝ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2)
    (w : ℤ) (σ : ℝ) (L : ℂ → ℂ) (Ω : ℝ), W.Δ ≠ 0 →
    (∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|) →
    Λ.g₂ = (W.c₄ : ℂ) / 12 → Λ.g₃ = (W.c₆ : ℂ) / 216 → 1 ≤ M →
    (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ)) →
    (w = 1 ∨ w = -1) → (∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ) →
    σ < 1 → DifferentiableOn ℂ L {s : ℂ | σ < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) → Z L →
    ((∃ ω ∈ Λ.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) ∨
      Ω = 2 * ∫ x in {x : ℝ | 0 < 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆},
        (Real.sqrt (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))⁻¹) →
      ‖iteratedDeriv r L 1‖ ≤
        B (∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) * Ω

open scoped Classical in
def w390447 (c : ℝ) (t : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 →
    (∀ s : Finset W.toAffine.Point, (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ t) ∧
    ∀ h : W.toAffine.Point → ℝ, h 0 = 0 →
      (∀ x y hxy, h (.some x y hxy) = Real.log (max |((x.num : ℤ) : ℝ)| ((x.den : ℕ) : ℝ))) →
      ∀ P, ¬ IsOfFinAddOrder P →
        c ≤ Filter.limUnder Filter.atTop fun i : ℕ => h ((2 ^ i : ℕ) • P) / (4 : ℝ) ^ i

def w802579 (N₁ : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ ∏ q ∈ W.Δ.natAbs.primeFactors, q →
    ∃ l : ℕ, l.Prime ∧ 11 < l ∧ (l : ℤ) ∣ W.Δ ∧ ¬ (l : ℤ) ^ 7 ∣ W.Δ

def w951207 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → w351061.w481361 ε K → ∀ r : ℕ,
    w857646 (fun _ => True) r (fun N => 10 ^ 6 * r.factorial * 4 ^ r * (13 + Real.log N) ^ (r + 1) *
      (N : ℝ) ^ (1 / 4 : ℝ) * w707298 ε K N) ∧
    ∀ n : ℕ, w857646 (fun L => ∀ s : ℂ, 1 < s.re → L s ≠ 0) r fun N =>
      10 ^ 6 * w482400 r n * (N : ℝ) ^ (1 / (n + 1) : ℝ) * w707298 ε K N

def w696731 : Prop :=
  ∀ (c : ℝ) (t : ℕ), 0 < c →
    (∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B → ∀ P : w131508 A B, ¬ IsOfFinAddOrder P →
      c * w444119 A B ≤ w633609 P) →
    (∀ A B : ℤ, w160820 A B ≠ 0 → ∀ s : Finset (w131508 A B), (∀ P ∈ s, IsOfFinAddOrder P) →
      s.card ≤ t) → w390447 (c / 2) t

def w995289 : Prop :=
  ∀ K : ℕ, 1 ≤ K → w351061.w481361 (1 / 500) K → w802579 (3 ^ 350 * K ^ 7)

end w387988
