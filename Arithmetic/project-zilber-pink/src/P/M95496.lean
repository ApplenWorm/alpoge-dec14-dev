module
public import P.M86503
public import P.M82356

@[expose] public section

noncomputable section
namespace w439130.w385435
open Module Real NumberField Matrix w351061
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ := v.elim (fun v => v a ^ v.mult) fun w => w a

structure v100803 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  w783438 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace v100803
variable (g : v100803 K n)
def v319926 (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) / finrank ℚ K
def w907786 : ℝ := (∑ᶠ v, (log (size v (g.A v).det) + ∑ j, g.y v j)) / finrank ℚ K
def v296260 : ℝ := (∑ᶠ (w : FinitePlace K) (_ : g.y (.inr w) ≠ 0), log (Ideal.absNorm w.maximalIdeal.asIdeal)) / finrank ℚ K
def v992012 (κ : ℝ) : Prop :=
  (∑ᶠ v, (log (⨆ p : Fin n × Fin n, max 1 (max (size v (g.A v p.1 p.2)) (size v ((g.A v)⁻¹ p.1 p.2)))) +
    ∑ j, |g.y v j|)) / finrank ℚ K ≤ κ ∧ g.v296260 ≤ κ ∧ IntermediateField.adjoin ℚ {a : K | ht a ≤ κ} = ⊤
def Over (g' : v100803 K' n) (ι : K →+* K') : Prop := ∀ v', ∃ (v : InfinitePlace K ⊕ FinitePlace K) (e : ℕ),
  (∀ a, size v' (ι a) = size v a ^ e) ∧ g'.A v' = (g.A v).map ι ∧ g'.y v' = e • g.y v
def Dual (g' : v100803 K n) : Prop := ∀ v, g'.A v = (g.A v)⁻¹ᵀ ∧ g'.y v = -g.y v
def w383869 (r T : ℕ) (κ b : ℝ) : Prop := ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (ι : K →+* K')
  (g' : v100803 K' n) (x : Fin r → Fin n → K'), finrank ℚ K' ≤ T ∧ g.Over g' ι ∧ g'.v992012 κ ∧
    LinearIndependent K' x ∧ (∀ a j, ht (x a j) ≤ κ) ∧ ∑ a, g'.v319926 (x a) ≤ b
end v100803

def w119723 : Prop := ∀ n, 0 < n → ∀ (K : Type) [Field K] [NumberField K] (g : v100803 K n),
  ∃ x ≠ 0, g.v319926 x ≤ g.w907786 / n + g.v296260 + log |(discr K : ℝ)| + 2
def w441623 : Prop := ∀ (n : ℕ) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
  (ι : K →+* K') (g : v100803 K n), (∃ g', g.Over g' ι) ∧ ∀ g', g.Over g' ι → g'.w907786 = g.w907786 ∧
    (∀ x, x ≠ 0 → g'.v319926 (ι ∘ x) = g.v319926 x) ∧
    ∀ κ, g.v992012 κ → IntermediateField.adjoin ℚ {a : K' | ht a ≤ κ} = ⊤ → g'.v992012 κ
def w085976 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (g : v100803 K n),
  (∀ x (c : K), x ≠ 0 → c ≠ 0 → g.v319926 (c • x) = g.v319926 x) ∧
  (∀ κ x, g.v992012 κ → x ≠ 0 → |g.v319926 x - Height.logHeight x / finrank ℚ K| ≤ κ + n) ∧
  (∀ x : Fin n → Fin n → K, LinearIndependent K x → g.w907786 ≤ ∑ a, g.v319926 (x a) + n ^ 2) ∧
  ∃ g', g.Dual g' ∧ g'.w907786 = -g.w907786 ∧ ∀ κ, g.v992012 κ → g'.v992012 κ
def w739983 : Prop := ∀ n, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g g' : v100803 K (n + 1))
  (l : Fin (n + 1) → K) (κ : ℝ), 1 ≤ κ → g.Dual g' → l ≠ 0 → g.v992012 κ → (∀ j, ht (l j) ≤ κ) →
    ∃ e : v100803 K n, e.v992012 (C * κ) ∧ e.w907786 = g.w907786 + g'.v319926 l ∧
      ∀ T κ' b, κ ≤ κ' → e.w383869 1 T κ' b → g.w383869 1 T (C * κ') (b + C)
def w465645 (n : ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : v100803 K n), finrank ℚ K ≤ d → g.v992012 (C * J) →
    g.w383869 1 T (C' * J) (g.w907786 / n + δ * J)
def w206143 : Prop := ∀ n, 0 < n → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g : v100803 K n)
  (x : Fin n → Fin n → K) (κ : ℝ), 1 ≤ κ → g.v992012 κ → LinearIndependent K x → (∀ a j, ht (x a j) ≤ κ) →
    ∃ e : v100803 K n, e.v992012 (C * κ) ∧ e.w907786 = g.w907786 - ∑ a, g.v319926 (x a) ∧
      ∀ T κ' b, κ ≤ κ' → e.w383869 1 T κ' b → g.w383869 n T κ' (∑ a, g.v319926 (x a) + b + C)
def w223562 : Prop := ∀ n, ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : v100803 K n), finrank ℚ K ≤ d → g.v992012 (C * J) →
    g.w383869 n T (C' * J) (g.w907786 + δ * J)
def w007955 {r t : ℕ} (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ) (B : Fin r → Fin t → K) : ℝ :=
  (∑ᶠ v, log (⨆ s : Fin r ↪ Fin t, size v (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y v (s e)))) / finrank ℚ K
def w530012 : Prop := ∀ t, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ), (Function.support y).Finite → ∀ (a b c : ℕ)
  (P : Fin a → Fin t → K) (Q : Fin b → Fin t → K) (R : Fin c → Fin t → K),
    LinearIndependent K (Fin.append (Fin.append P Q) R) →
    w007955 y (Fin.append (Fin.append P Q) R) + w007955 y P ≤
      w007955 y (Fin.append P Q) + w007955 y (Fin.append P R) + C

def w105428 : Prop := w119723 → w441623 → w085976 → w759970.v647082 → w465645 2
def w166426 : Prop := w441623 → w085976 → w739983 → w465645 2 → ∀ n, 0 < n → w465645 n
def w677616 : Prop := w441623 → w085976 → w206143 → (∀ n, 0 < n → w465645 n) → w223562
def w151290 : Prop := w441623 → w085976 → w223562 → w530012 → v212767

end w439130.w385435
