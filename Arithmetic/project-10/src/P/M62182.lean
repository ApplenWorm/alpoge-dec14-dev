module
public import P.M74964

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

noncomputable def w570503 (g : ℍ → ℂ) (s : Set ℍ) : ℝ≥0∞ :=
  ∫⁻ z in ((↑) : ℍ → ℂ) '' s, ‖g (ofComplex z)‖ₑ ^ 2

def v815277 (h Y : ℝ) : Set ℍ := {τ | 0 ≤ τ.re ∧ τ.re < h ∧ Y ≤ τ.im}

def w629803 : Prop :=
  ∀ (g : ℍ → ℂ) (γ : SL(2, ℤ)) (s : Set ℍ), MeasurableSet (((↑) : ℍ → ℂ) '' s) →
    w570503 (g ∣[(2 : ℤ)] γ) s = w570503 g ((fun τ => γ • τ) '' s)

def w127040 : Prop :=
  ∀ (g : ℍ → ℂ) (h Y : ℝ) (b : ℕ → ℂ), 0 < h → 0 < Y → b 0 = 0 →
    (∀ τ : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam h τ ^ n) (g τ)) →
      w570503 g (v815277 h Y) =
        ∑' n : ℕ, ENNReal.ofReal (h ^ 2 * ‖b n‖ ^ 2 * exp (-4 * π * n * Y / h) / (4 * π * n)) ∧
      w570503 g (v815277 h Y) ≠ ⊤

def w955934 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    w669086 f a → w041862 a → ∀ Y : ℝ, 0 < Y →
      w570503 f (v815277 1 Y) ≤ ENNReal.ofReal (C * Y ^ (-1 - δ))

def w049898 : Prop := w127040 → w878810 → w955934

def w254099 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    ENNReal.ofReal (w105180 f) =
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ∧
    ENNReal.ofReal (w105180 f) ≤ 2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})

def w178209 : Prop := w127040 → w629803 → w254099

def w018133 : Prop :=
  ∀ (M : ℕ) (τ : ℍ) (c₀ d₀ : ℤ), 1 ≤ M → 1 / 2 ≤ τ.im → τ.im ≤ 2 * M →
    ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧ v.1 ≡ c₀ [ZMOD M] ∧ v.2 ≡ d₀ [ZMOD M] ∧
      ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im

def w434498 : Prop :=
  ∀ (g : ℍ → ℂ) (Y : ℝ) (s : Set SL(2, ℤ)), Continuous g → (∀ τ : ℍ, g (ModularGroup.T • τ) = g τ) →
    (∀ γ ∈ s, ∀ γ' ∈ s, γ 1 = γ' 1 → γ = γ') →
      ∑' γ : s, w570503 (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
        (ModularGroup.fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ 2 * w570503 g (v815277 1 Y)

def w637685 : Prop := w629803 → w434498

def w018171 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    (M.totient * (2 * M) : ℝ≥0∞) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) ≤
      2 * ∑' k : ℕ, w570503 f (v815277 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)))

def w245246 : Prop := w018133 → w434498 → w018171

def w838036 : Prop := w955934 → w254099 → w018171 → w878810 → w680558

def w703991 (M : ℕ) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ) (w : ℂ) : Prop :=
  ∃ τ : Fin k → ℍ, (∀ i, c * w924160 a (τ i) - w ∈ L.lattice) ∧
    ∀ i j, ∀ γ ∈ Gamma0 M, γ • τ i = τ j → i = j

def w392282 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → w669086 f a → IsOpen {w | w703991 M a c L k w}

def w961219 : Prop := w179665 → w392282

def w112804 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → w669086 f a → w486777 (Gamma0 M) a c L → ∃ B : Set ℂ, B.Countable ∧
      ∀ k : ℕ, closure {w | w703991 M a c L k w} ⊆ B ∪ {w | w703991 M a c L k w}

def w892340 : Prop := w179665 → w112804

def w040984 : Prop :=
  ∀ (g : ℂ → ℂ) (U s : Set ℂ), IsOpen U → DifferentiableOn ℂ g U → s ⊆ U → MeasurableSet s →
    {z ∈ U | deriv g z = 0}.Countable →
      AEMeasurable (fun w : ℂ => ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞)) ∧
      ∫⁻ w : ℂ, ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞) = ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2

def w034067 : Prop :=
  ∀ (L : PeriodPair) (n : ℂ → ℝ≥0∞) (k : ℝ≥0∞), AEMeasurable n →
    ((∀ᵐ w : ℂ, k ≤ ∑' l : L.lattice, n (w + l)) → k * ENNReal.ofReal (w584664 L) ≤ ∫⁻ w, n w) ∧
    ((∀ᵐ w : ℂ, ∑' l : L.lattice, n (w + l) ≤ k) → ∫⁻ w, n w ≤ k * ENNReal.ofReal (w584664 L)) ∧
    0 < w584664 L

def w137503 : Prop :=
  w179665 → w392282 → w112804 → w040984 → w034067 → w254099 → w712928

def w366729 : Prop :=
  w179665 → w040984 → w034067 → w254099 → w712928 → w863120

def w804137 : Prop :=
  ∀ (N p : ℕ) (g : ℍ → ℂ) (β : SL(2, ℤ)), p.Prime → β 0 0 = 1 → β 1 0 = -N → (p : ℤ) ∣ β 1 1 →
    (∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) → ∀ γ ∈ Gamma0 N,
      (g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)) ∣[(2 : ℤ)] γ =
        g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)

def w881401 : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (e : ℤ), p.Prime → w669086 f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = e * a n) → p ∣ M

def w085484 : Prop := w804137 → w881401

def w679899 : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), p.Prime → w669086 f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = 0) → p ^ 2 ∣ M

def w868615 : Prop := w804137 → w881401 → w679899

def w321524 : Prop := w160331 → w881401 → w679899 → w665571

def w944073 : Prop :=
  ∀ (N p k : ℕ), p.Prime → p ∣ N → ∀ γ ∈ Gamma0 N, ∃ (ρ : Equiv.Perm (Fin (p ^ k)))
    (δ : Fin (p ^ k) → SL(2, ℤ)), ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (p : ℤ) ^ k] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (p : ℤ) ^ k]

def w283263 : Prop := w179665 → w944073 → w160331 → w632836

end w387988
