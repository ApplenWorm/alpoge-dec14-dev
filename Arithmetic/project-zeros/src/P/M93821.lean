module

public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

structure w780015 (c : ℕ) (sc : w816080) (g : w566519) {Pl w776805 σ : Type} [Fintype σ] (e : w561867 Pl w776805 σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) (H : ℝ) : Prop where
  prime : q₀.Prime
  w775467 : (q₀ : ℝ) ≤ sc.T
  w599225 : l + L ≤ g.K
  w773369 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  depth : m ≤ sc.n
  w321324 : ∀ α, w849085 m (st α)
  le_one : ∀ α j μ, st α j μ ≤ 1
  tiles : ∀ α, g.w616240 (st α)
  supp : ∀ α j μ, st α j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i
  w284285 : w535324 e st
  w265841 : ∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α
  w118401 : ∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α
  w311812 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α
  w328857 : ∀ α, Real.log (Q α) ≤ sc.T / 100
  w833329 : w152899 e Q (H * (g.β * sc.T) ^ c) 1
  w587268 : 1 ≤ H
  w821431 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)
  card_le : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)

end w920300.v307400
