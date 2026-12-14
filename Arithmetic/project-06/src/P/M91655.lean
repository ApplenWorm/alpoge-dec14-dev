module

public import P.M96835

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

structure v999155 (M : w322504.{0} K) (k : ℕ) where
  g : Fin k → Matrix (Fin 2) (Fin 2) K
  det : ∀ v, (g v).det ≠ 0
  w560302 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0
  z : Fin k → M.F
  R : Fin k → ℕ
  int : ∀ v, w327685 (z v) (R v)

namespace v999155
variable {k : ℕ} (D : v999155 M k)
def w492462 : ℕ := ∑ v, D.R v
def v957874 (v : Fin k) (p : K × K) : K := D.g v 0 0 * p.1 + D.g v 0 1 * p.2
def w932892 (p : K × K) : Prop := p ≠ 0 ∧ ∀ v, D.v957874 v p ≠ 0
def w915440 (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (w264436 fun j : Fin e => (D.z v).step (D.R v - j)).map (w741098 (D.g v) e)
def w643321 (e e' : ℕ) : M.Sub (Fin e') := ⨆ i : Fin (e' - e + 1), (D.w915440 e).map (w165934 (X ^ (i : ℕ)) e e')
def w524508 : K[X] := ∏ v, w881701 (D.g v) 0 ^ (2 * D.R v)
def w977455 (e : ℕ) : w889322 M := fun e' =>
  (D.w643321 (min e (2 * D.w492462 + 1)) (e' + 2 * D.w492462)).v663963 (w165934 D.w524508 e' (e' + 2 * D.w492462))
def w687699 (e : ℕ) : ℝ := w322504.w553964 (D.w915440 e) - w322504.w553964 (D.w915440 (e - 1))
def v498322 (a : ℝ) : ℕ := ((D.w492462 : ℤ) - ⌈a⌉ + 1).toNat

def w850399 (𝔟 : w657597 M) : ℝ := ∑ v, 𝔟.w625229 (D.g v) (D.z v) (D.R v) - 𝔟.v201174
def w943908 (c : w569116 M) : ℝ := ∑ v, c.w625229 (D.g v) (D.z v) (D.R v) - c.v201174
end v999155
end w904492
end w357961
