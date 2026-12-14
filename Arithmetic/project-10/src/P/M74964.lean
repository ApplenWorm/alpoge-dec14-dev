module
public import P.M22568

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def w083312 (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  p - Nat.card {z : ZMod p × ZMod p // (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2}

def w264385 (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ := if (p : ℤ) ∣ W.Δ then 0 else 1

def w352087 (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ p n : ℕ, p.Prime →
    a (p * n) = w083312 W p * a n - if p ∣ n then w264385 W p * p * a (n / p) else 0

def w669086 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ)

noncomputable def w944940 (a : ℕ → ℤ) (q : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) / n * q ^ n

noncomputable def w924160 (a : ℕ → ℤ) (τ : ℍ) : ℂ := w944940 a (Function.Periodic.qParam 1 τ)

def w486777 (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : Prop :=
  ∀ γ ∈ Γ, ∀ τ : ℍ, c * (w924160 a (γ • τ) - w924160 a τ) ∈ L.lattice

noncomputable def w822249 (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : ℕ∞ :=
  ⨆ w : ℂ, {x : MulAction.orbitRel.Quotient Γ ℍ |
    ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * w924160 a τ - w ∈ L.lattice}.encard

noncomputable def w105180 {M : ℕ} (f : CuspForm (Gamma0 M) 2) : ℝ :=
  ∑ᶠ σ : SL(2, ℤ) ⧸ Gamma0 M, ∫ z in ((↑) : ℍ → ℂ) '' ModularGroup.fd,
    ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z)‖ ^ 2

def w868674 (W : WeierstrassCurve ℤ) (L : PeriodPair) {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    Prop :=
  W.Δ ≠ 0 ∧ w588313 W ∧ w266749 (W.map (Int.castRingHom ℂ)) L ∧ 1 ≤ M ∧
    w669086 f (W.baseChange ℚ).LFunction

def w217310 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), w868674 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ w486777 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        w822249 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧ (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ)

def w606563 : Prop := w705132 → w217310

def w369737 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → w266749 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    w352087 W a → w669086 f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ w486777 (Gamma0 M) a c L

def w712928 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → w669086 f a → w486777 (Gamma0 M) a c L →
      ∃ D : ℕ, w822249 (Gamma0 M) a c L = D ∧
        D * w584664 L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * w105180 f

def w863120 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c D : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → w669086 f a → w486777 (Gamma0 M) a c L → w822249 (Gamma0 M) a c L = D →
      D * w584664 L = 4 * π ^ 2 * (c : ℝ) ^ 2 * w105180 f

def w041862 (a : ℕ → ℤ) : Prop := ∀ n : ℕ, |(a n : ℝ)| ≤ n.divisors.card * √n

def w680558 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    w669086 f a → w041862 a → w105180 f ≤ C * (M : ℝ) ^ (1 + δ)

def w160331 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), p.Prime →
    (¬ (p : ℤ) ∣ W.Δ → w083312 W p ^ 2 ≤ 4 * p) ∧
    ((p : ℤ) ∣ W.Δ → w083312 W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1)

def w679609 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), w352087 W a → w041862 a

def w913609 : Prop := w160331 → w679609

def w224247 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    w352087 W (W.baseChange ℚ).LFunction

def w665571 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), W.Δ ≠ 0 →
    w352087 W a → w669086 f a → w445573 W ∣ M

def w967435 : Prop :=
  w224247 → w679609 → w665571 → w369737 → w712928 →
    w680558 → w735541 → w713410 → w217310

def w179665 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → w669086 f a →
    AnalyticOnNhd ℂ (w944940 a) (Metric.ball 0 1) ∧
    (∀ (σ : SL(2, ℤ)) (τ : ℍ), HasDerivAt (fun z : ℂ => w924160 a (σ • ofComplex z))
      (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) τ) ∧
    (∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ,
      w924160 a (γ • τ) - w924160 a τ = w924160 a (γ • τ') - w924160 a τ') ∧
    ∀ σ : SL(2, ℤ), ∃ l : ℂ, Filter.Tendsto (fun τ : ℍ => w924160 a (σ • τ)) atImInfty (nhds l)

open scoped Classical in
noncomputable def w093789 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then 0
  else -2 / (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃)

def w932428 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (a : ℕ → ℤ), W.Δ ≠ 0 →
    w266749 (W.map (Int.castRingHom ℂ)) L → w352087 W a →
      ∃ b : ℕ → ℤ, ∀ᶠ q in nhds (0 : ℂ),
        HasSum (fun n : ℕ => (b n : ℂ) * q ^ n) (w093789 (W.map (Int.castRingHom ℂ)) L (w944940 a q))

def w632836 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    w352087 W a → w669086 f a → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧
      ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
        m * (w924160 a (γ • τ) - w924160 a τ) = w924160 a (γ' • τ) - w924160 a τ

end w387988
