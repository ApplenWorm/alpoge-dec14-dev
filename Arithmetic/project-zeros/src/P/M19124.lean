module
public import P.M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {w : w883580.w178017}

def w298231 (g : w566519) (i₀ kl w202795 k row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795),
    if (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k) then (g.w158275 i).indicator 1 μ else 0

theorem w472239 (g : w566519) {κ k : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 κ k) :
    w437361 g i₀ kl w202795 α = w298231 g i₀ kl w202795 k α.2 := rfl

def w559094 (m k : ℕ) : ℝ≥0 := ((m - k : ℕ) : ℝ≥0) / (5 * m)

def w117147 (g : w566519) (i₀ kl w202795 m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) : ℕ → ℕ → ℝ → ℝ≥0 := fun row j μ =>
  if row ≤ k ∧ t row j μ = 1 then w559094 m k + (1 - w559094 m k) * w298231 g i₀ kl w202795 k row j μ else t row j μ

def w958551 (g : w566519) (i₀ kl w202795 m : ℕ) : ℕ → ℕ → ℕ → ℝ → ℝ≥0
  | 0 => w298231 g i₀ kl w202795 m
  | d + 1 => w117147 g i₀ kl w202795 m (m - (d + 1)) (w958551 g i₀ kl w202795 m d)

def w847949 (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if t row j μ = 1 then 1 else 0

def w570461 (m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if t row j μ = 1 then w559094 m k else t row j μ

def w689578 {κ m k : ℕ} (Q q' : ℕ) :
    ((w536022 κ m → ZMod Q) × (w536022 κ k → ZMod q')) ≃ ((w536022 κ m → ZMod Q) × (w536022 κ k → ZMod q')) where
  toFun V := (fun α => V.1 α - ((w269484 (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  invFun V := (fun α => V.1 α + ((w269484 (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def w917177 {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : w889322 w (w536022 κ m → ZMod Q)) (y₂ : w889322 w (w536022 κ k → ZMod q')) :
    w889322 w ((w536022 κ m → ZMod Q) × (w536022 κ k → ZMod q')) :=
  v477383.add (v477383.v663963 Prod.fst v477383.w668252 y₁) (v477383.v663963 Prod.snd v477383.w650351 y₂)

def w213313 {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : w889322 w (w536022 κ m → ZMod Q))
    (y₂ : w889322 w (w536022 κ k → ZMod q')) : w889322 w (w536022 κ m → ZMod Q) :=
  v477383.push (v477383.v663963 (w689578 (κ := κ) (m := m) (k := k) Q q') (v477383.w546029 _) (w917177 y₁ y₂))

end w920300.v193216.w058697
