module

public import P.M65327

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466

variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

def w716736 (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → w189047 := w773381 A fun α => w189047.w225257 (f α)

structure v724991 (sc : w816080) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (e : w561867 Pl w776805 σ) (f : σ → ℤ → ℕ)
    (A : ℝ≥0) (q : σ → ℕ) (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0) : Prop where
  w350050 : w648824.w841544 sc
  w890138 : 0 < η
  w904357 : 1 / 2 ≤ A
  w349825 : A ≤ 1
  w079639 : ∀ α j, f α j ≤ m
  w206267 : m ≤ sc.n
  w284285 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1
  ok : ∀ α, (w716736 A f α).v364617 m k₀ k₁
  w274595 : 0 ≤ k₀
  ratio : Real.exp (k₁ * η) ≤ 1.9
  w117456 : e.w077896 a q
  w365539 : ∀ α, ∃ j : ℕ, q α = 2 ^ j
  w256299 : a ≤ 2
  w354613 : 3 ≤ k
  w470813 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  w685156 : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  w162176 : 0 < t
  w193262 : lam = k * (t : ℝ)
  w571296 : 16 * h ≤ lam
  w318159 : (t : ℝ) ≤ h
  w938749 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)
  w144903 : 4 ≤ J
  w449225 : J ≤ sc.T
  w230822 : 0 ≤ ϖ
  w788387 : ϖ ^ 2 = 10 * Real.log J / J

def w206157 (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn : ℝ) (wi : ℤ) : Prop :=
  0 ≤ wi ∧ (wi : ℝ) ≤ Hn ∧ ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0

def w352927 (e : w561867 Pl w776805 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → w189047 :=
  e.w203862 (w716736 A f) f (w561867.v054334 h η lam)

def w107891 {σ Pl w776805 : Type} [Fintype σ] [Fintype Pl] (sc : w816080) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ)
    (e : w561867 Pl w776805 σ) (f : σ → ℤ → ℕ) (A : ℝ≥0) (a k c : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) : ℝ :=
  A * h * (∑ π, ((w189047.w225257 (f (e.up π))).wt η m k₀ k₁ - (w189047.w225257 (f (e.lo π))).wt η m k₀ k₁)) *
      Real.log a +
    Fintype.card σ * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)))

end w920300.w502244
