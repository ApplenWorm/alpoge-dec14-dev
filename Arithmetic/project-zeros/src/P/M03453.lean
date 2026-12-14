module
public import P.M75473
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

structure w111917 (c : ℕ) (Θ : ℝ) (w : w883580.w178017) (sc : w816080) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ]
    [DecidableEq Φ] (k₀ : ℤ) (z lo U w683295 US zc δ δ₁ o e Λ : ℝ) : Prop where
  env : w502244.w579524 c Θ sc h η (Fintype.card (w386538 Φ β r))
  w776342 : (w021946 β r : ℝ) ≤ Θ
  w687568 : z ≤ Θ
  w419725 : Real.exp (-(k₀ * η)) ≤ Θ
  w146718 : 1 / β ≤ Θ
  r_le : r ≤ sc.n
  w746093 : w502244.w332475 w sc h η r k₀ (w517947 η) w683295 US zc
  w241194 : w683295 ≤ lo
  w546014 : w683295 ≤ sc.T ^ (1 / 2000 : ℝ)
  w211571 : U + 30 * Real.log sc.T ≤ US
  w716809 : US ≤ sc.T ^ (1 / 1000 : ℝ)
  w883062 : z + 20 * Real.log sc.T + sc.T ^ (1 / 2000 : ℝ) ≤ U
  w107826 : Real.log h ≤ sc.T ^ (1 / 4000 : ℝ)
  w898879 : w683295 + 2 * sc.T ^ (1 / 4000 : ℝ) + 40 * Real.log sc.T ≤ US
  card_le : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ)
  w788589 : w683295 ≤ Θ ^ 2
  w832733 : 0 ≤ δ
  w983140 : 0 ≤ δ₁
  w690389 : 0 ≤ o
  w270443 : 0 ≤ e
  w715459 : 0 ≤ Λ

theorem w111917.mono {c c' : ℕ} {Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U w683295 US zc δ δ₁ o e Λ : ℝ} (hc : c ≤ c')
    (hR : w111917 c' Θ w sc h η β r Φ k₀ z lo U w683295 US zc δ δ₁ o e Λ) :
    w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc δ δ₁ o e Λ :=
  { hR with env := w502244.w579524.mono hc hR.env }

end w920300.v468098
