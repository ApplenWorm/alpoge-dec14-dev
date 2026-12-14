module
public import P.M92599
public import P.M47207
public import P.M34018
public import P.M81457

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime]

def w784561 {M : w322504.{0} (w702044 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) : w250134 p M :=
  v090231 p (N.map (v343061 (K := w702044 p) p)) fun v => z (Function.invFun (v343061 (K := w702044 p) p) v)

def w441589 (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ)

def w975879 (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  μ.toNNReal * w322081 N fun v => d v m μ / μ.toNNReal

def w418272 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => w883580.v036057 p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) + w441589 N (a - c) m μ) / 2

def w994188 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => w883580.v036057 p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) - w441589 N (a - c) m μ) / 2

def w401640 (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    ℝ :=
  (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in v383305 p, ((w975879 N (a - c) m μ : ℝ) ^ 2 - (w441589 N (a - c) m μ : ℝ) ^ 2) ∂w099946 p

def w287704 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then w868153 U else if i = m then (1 - ε) • w868153 U else 0

def w352953 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then w868153 U else if i = m then ε • w868153 U else 0

variable {W : w630197 p} {D : v873289 W}

def w045069 (S : w911996 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : w131897 → ZMod (p ^ n)) : w250134 p W.M :=
  (N.card : ℝ≥0)⁻¹ • w784561 N fun v => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v

end w883580.Cone
