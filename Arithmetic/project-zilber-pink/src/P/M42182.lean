module

public import P.M44995
import P.M87349
import P.M28602
import P.M70671

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {p : ℕ} [Fact p.Prime]
theorem w072927 {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (w354910.const (p := p) l).w617790 m =
      (w354910.const (p := p) l).w617790 m') : m = m' :=
  w499768.w072927 h h' e
theorem w238115 (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬w030636 p m l}.Countable :=
  w499768.w238115 m
theorem w617920 (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {l : ℝ≥0} (hl : w030636 p m l) (γ : w354910 (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((w354910.const l).add (γ.smul ε)).w617790 m +
      ((w354910.const l).v412161 (γ.smul ε)).w617790 m -
      2 * (w354910.const (p := p) l).w617790 m) / ε) (𝓝[>] 0) (𝓝 0) :=
  w499768.w617920 m h hl γ
theorem w404252 (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (R : w354910 (p := p) → w354910 (p := p) → Prop)
    (congr : ∀ γ γ' δ δ', (∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) → R γ γ' → R δ δ')
    (add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ'))
    (smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)) (neg : ∀ γ γ', R γ γ' → R γ' γ)
    (pos : ∀ γ γ', R γ γ' → R (γ.v412161 γ') (.const 0))
    (lim : ∀ γ γ', (∀ ε > 0, ∃ δ δ', R δ δ' ∧
      ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε) → R γ γ')
    (one : R (.const 1) (.const 0))
    (star : ∀ l, 0 < l → R ((w354910.const l).w929785.add (w354910.const l).w359030) (.const 0))
    (γ γ') : R γ γ' :=
  lim γ γ' fun _ hε => w499768.v556251.w409602 ⟨add, smul, neg, pos, one, star⟩ h γ γ' hε
end w357961.w080701
