module
public import P.M37901

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w025597 : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℂ), w069693 x → ∀ η : ℝ, 0 < η → ∀ M : ℕ,
    ∃ p : ℕ, M ≤ p ∧ 0 < p ∧ ∀ j, ‖x j ^ p - 1‖ < η

def w944254 : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ), Function.Injective z → (∀ m, (w389621 e z m).im = 0) →
    ∀ (R : ℝ) (m : ℕ), (w429092 e z R m).im = 0

def w663054 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (a b : K) (h : ℕ), a ≠ 0 → b ≠ 0 →
    w321066 a ≤ h → w321066 b ≤ h → ‖σ a‖ < ‖σ b‖ →
    ‖σ a‖ ≤ (1 - 1 / (w230892 (Module.finrank ℚ K) h : ℝ)) * ‖σ b‖

def w218396 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), x ≠ 0 →
    w321066 x < 1 / (w601773 (Module.finrank ℚ K) : ℝ) → ∃ m : ℕ, 0 < m ∧ x ^ m = 1

def w637014 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (y : K), y ≠ 0 →
    2 * (Module.finrank ℚ K : ℝ) * w321066 y =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)| + ∑ᶠ v : FinitePlace K, |Real.log (v y)|

def w643663 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      w321066 (∑ i ∈ S, x i) ≤ ∑ i ∈ S, w321066 (x i) + S.card * Real.log 2) ∧
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      w321066 (∏ i ∈ S, x i) ≤ ∑ i ∈ S, w321066 (x i)) ∧
    (∀ x : K, 0 ≤ w321066 x) ∧
    (∀ z : ℤ, w321066 (z : K) ≤ Real.log (|(z : ℝ)| + 1)) ∧
    (∀ (τ : K →+* K) (x : K), w321066 (τ x) = w321066 x) ∧
    ∀ (σ : K →+* ℂ) (x : K), ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * w321066 x)

def w688536 : Prop :=
  ∀ (n : ℕ) (ν : Fin n → ℂ), w069693 ν → ∀ (r β : ℕ) (b : Fin r → Fin n → ℤ),
    (∀ i j, |b i j| ≤ β) →
    (∀ c : Fin n → ℤ, w337575 ν c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)) →
    ∃ (s : ℕ) (B : Fin n → Fin s → ℤ) (y : Fin s → ℂ), s ≤ n ∧ w069693 y ∧
      (∀ j i, |B j i| ≤ w684701 n β) ∧ (∀ j, ν j = w337575 y (B j)) ∧
      ∀ x : Fin s → ℂ, w069693 x → ∀ c : Fin n → ℤ, w337575 ν c = 1 →
        w337575 (fun j => w337575 x (B j)) c = 1

def w068704 : Prop :=
  ∀ (n : ℕ) (ν z : Fin n → ℂ), w069693 ν → w069693 z →
    (∀ c : Fin n → ℤ, w337575 ν c = 1 → w337575 z c = 1) →
    ∀ k κ : ℕ, 0 < k → 0 < κ →
    (∀ c : Fin n → ℤ, (∀ j, |c j| ≤ w496017 n k) → w337575 ν c ≠ 1 →
      1 / (κ : ℝ) ≤ ‖w337575 ν c - 1‖) →
    ∀ N₀ : ℕ, ∃ q : ℕ, N₀ ≤ q ∧ q < N₀ + w850194 n k κ ∧
      ∀ j, ‖ν j ^ q - z j‖ < 1 / (k : ℝ)

def w948250 : Prop :=
  ∀ (s m : ℕ) (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ),
    (∀ x, w069693 x → (w964535 c e x).im = 0) → ∀ (D : ℕ) (t : ℝ), 0 < t →
    ∃ x : Fin s → ℂ, w069693 x ∧
      (∀ y, w069693 y → (w964535 c e x).re + t * w235638 D x ≤
        (w964535 c e y).re + t * w235638 D y) ∧
      ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
        -(1 / (t * D)) * ∑ i, (e i j : ℂ) * c i * w337575 x (e i)

def w673999 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (p : Polynomial K) (h : ℕ), p ≠ 0 →
    (∀ i, w321066 (p.coeff i) ≤ h) → ∀ y : ℂ, y ≠ 0 → (p.map σ).eval y = 0 →
    1 / (((p.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h)) ≤ ‖y‖

end w439130.v447140.v804606
