module
public import P.M62182
public import P.M83014

@[expose] public section

namespace w387988

open w351061 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def w682200 (a : ℕ → ℤ) (G : ℂ → ℂ) : Prop :=
  Differentiable ℂ G ∧ ∀ s : ℂ, 2 < s.re → G s = LSeries (fun n => (a n : ℂ)) s

def w917580 {M : ℕ} (f : CuspForm (Gamma0 M) 2) : Prop :=
  ∃ w : ℤˣ, ∀ τ τ' : ℍ, (M : ℂ) * τ * τ' = -1 → f τ' = ((w : ℤ) : ℂ) * M * (τ : ℂ) ^ 2 * f τ

def v732368 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) : Prop :=
  (θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) ∨ (θ = 1 / 4 ∧ w917580 f)

open scoped Classical in
noncomputable def w663271 (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m

open scoped Classical in
noncomputable def v292456 (W : WeierstrassCurve ℚ) {k : ℕ} (P : Fin k → W.toAffine.Point) : ℝ :=
  (Matrix.of fun i j => (w663271 W (P i + P j) - w663271 W (P i) - w663271 W (P j)) / 2).det

open scoped Classical in
noncomputable def w263570 (W : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (AddCommGroup.torsion W.toAffine.Point)

open scoped Classical in
def w916614 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), w868674 W L f →
    w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (M : ℝ) ^ (1 / 2 + θ + δ) * w822358 (W.map (Int.castRingHom ℝ)) *
          v292456 (W.baseChange ℚ) P

def w015398 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), w868674 W L f →
    w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) → n ≠ 0 →
        (n : ℝ) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def w257256 : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), w868674 W L f →
    w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      w822358 (W.map (Int.castRingHom ℝ)) * v292456 (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (w263570 (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, w663271 (W.baseChange ℚ) (Q i) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def w247297 : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      c * log (w019674 (W.map (Int.castRingHom ℂ))) ^ k ≤ v292456 (W.baseChange ℚ) P

def w760407 : Prop := w705132 → w916614 ∧ w015398 ∧ w257256 ∧ w247297

def w713818 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → w669086 f a →
    (∃ G, w682200 a G) ∧ ∀ G, w682200 a G → ∀ s : ℂ,
      MellinConvergent (fun t : ℝ => f (ofComplex (Complex.I * t))) s ∧
      G s = (2 * π : ℂ) ^ s / Complex.Gamma s * mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s

def w769024 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → w669086 f a →
    w041862 a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def w521176 : Prop := w127040 → w254099 → w629803 → w680558 → w769024

def w675782 : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def w331183 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → w669086 f a →
    w041862 a → w682200 a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def w875963 : Prop := w713818 → w769024 → w675782 → w331183

def w979230 : Prop :=
  ∀ A δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G →
    (∀ s : ℂ, 1 < s.re → G s ≠ 0) → (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * exp (δ * m)

def w200503 : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ)
    (θ : ℝ), 1 ≤ M → w669086 f a → a 1 = 1 → w041862 a → w682200 a G →
    v732368 f G θ → ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ)

def w542734 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ),
    1 ≤ M → w669086 f a → w041862 a → w682200 a G → w917580 f →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * (M : ℝ) ^ (1 / 4 + δ)

def w403937 : Prop := w713818 → w878810 → w542734

def w577259 : Prop := w331183 → w979230 → w542734 → w200503

def w123443 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M l : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M →
    w352087 W a → w669086 f a → w682200 a G → l.Prime → ¬ l ∣ M → ¬ (l : ℤ) ∣ W.Δ →
      ∃ γ ∈ Gamma0 M, ((l + 1 - w083312 W l : ℤ) : ℂ) * G 1 = w924160 a (γ • I) - w924160 a I

def w937430 : Prop := w713818 → w179665 → w123443

def w422894 : Prop :=
  ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def w388049 : Prop :=
  w224247 → w679609 → w160331 → w665571 → w369737 → w123443 →
    w422894 → w200503 → w903032 → w015398

def w247894 : Prop :=
  ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm → 0 < μ →
    (∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, B i j * v i * v j) →
      ∃ U : GL (Fin k) ℤ, ∏ l, ∑ i, ∑ j, B i j * U l i * U l j ≤ (4 / 3) ^ (k * (k - 1) / 2) * B.det

open scoped Classical in
def w246043 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ w131508 A B), w160820 A B ≠ 0 ∧ w102580 A B ∧
      c * log (w019674 (W.map (Int.castRingHom ℂ))) ≤ w444119 A B ∧
      ∀ P, w663271 (W.baseChange ℚ) P = w633609 (e P)

def w137700 : Prop := w880273 → w003640 → w246043

def w372742 : Prop :=
  w246043 → w200687 → w905640 → w247894 → w247297

def w071733 : Prop :=
  w224247 → w679609 → w665571 → w200503 → w903032 →
    w246043 → w438369 → w247297 → w916614

def w823320 : Prop :=
  w916614 → w516861 → w246043 → w200687 → w905640 → w247894 →
    w257256

end w387988
