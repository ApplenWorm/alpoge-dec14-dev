module

public import P.M60266
public import P.M48366

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

variable {w : w883580.w178017}

abbrev w536022 (κ m : ℕ) : Type := Fin κ × Fin (m + 1)

abbrev w799124 {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) : Type := ↥𝓔 × (w536022 κ m → ZMod N)

def w877402 {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) : w799124 𝓔 N → w536022 κ m → ℤ :=
  fun x α => (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ)

def w954675 {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : w889322 w (w799124 𝓔 N) :=
  w966174 ϖ R fun v => v211162 m v (w877402 𝓔 N)

def w204465 {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : w889322 w (w799124 𝓔 N) :=
  v477383.w145985 (5 * m) (w954675 (w := w) 𝓔 N ϖ R)

def w437361 (g : w566519) {κ m : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795),
    if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (g.w158275 i).indicator 1 μ else 0

def w137588 {κ m : ℕ} {𝓔 : Finset (w536022 κ m → ℤ)} {N N₁ : ℕ} (x : w799124 𝓔 N) (D : w536022 κ m → ZMod N₁) :
    w799124 𝓔 N :=
  (x.1, w961946 x.2 D)

end w920300.Filter
