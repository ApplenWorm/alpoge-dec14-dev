import P.M16428
import P.M50334
import P.M41196
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def w482735 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), w107569 L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R)
      (w461042 : FinitePlace K → Fin n → Fin R), v249888 L T w254510 w461042 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), w226327 (w911996.w539137 L T w254510 w461042) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -w289223 (w911996.w539137 L T w254510 w461042) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (w285502 T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (w111614 K h₁ + S₀) ≤ h →
      v818239 (v633096 (w209229 x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def w968121 : Prop :=
  ∀ (w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ w075691 : ℕ → ℕ → ℕ → ℕ), w065262 w939421 → w750765 C₃ →
    w425427 w075691 → w641208 → w939032 → w589174 →
        w284861 → w482735 (w235643 w939421 C₃ w075691)

def w494386 (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def w768717 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w694788 : ℕ → ℕ), w040129 →
    w750765 C₃ → w191038 C₇ → w629605 → w306568 →
        w159629 Cₛ → w858582 w694788 →
    w482735 G → w748405 (w414760 G C₃ C₇ Cₛ w694788) w494386

def w926357 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    w833705 (w865166 (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ w820413 x

def w329151 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (w694788 : ℕ → ℕ), w040129 →
    w750765 C₃ → w191038 C₇ → w858582 w694788 → w482735 G →
        w926357 →
    w634511 fun n d t => w414760 G C₃ C₇ (fun _ _ _ => 0) w694788 n (n + 1) d t

end w403962.w560503
