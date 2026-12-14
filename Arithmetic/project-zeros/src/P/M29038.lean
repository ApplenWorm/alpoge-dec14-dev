module
public import P.M05742
public import P.M81457
public import P.M67832
public import P.M23717

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}

def v617641.v749107 (p : ℕ) [Fact p.Prime] (v : v617641) : OnePoint (w702044 p) := v343061 (K := w702044 p) p (v617641.v500975 p v)

structure w769085 (n : ℕ) (U : Set ℝ) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (v₀ : ℤ)
    (c : Fin (r + 1) → ℕ → ℝ≥0) (η : w250134 p W.M) : Prop where
  w361703 : η.w106031
  fix : ∀ s, v050344 Z (η.v892529 s)
  pos : ∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η
  neg : ∀ B : w036615, -w790473 p n (w908345 c U) ≤ w530770 (w628217.w220534 _ (B.v480196 W)) η
  w803044 : w225675 η ^ 2 = w183652 p n (w908345 c U) (w908345 c U)
  con : ∀ y, w228431 n y → w118923 p (w868153 U) (w908345 y U) →
    w183652 p n (w908345 y U) (w908345 c U) ≤ w628217.v748064 (v617641.v749107 p (some v₀)) (w085783 S n (w908345 y U) Z v₀) η
  fib : w118923 p (w868153 U) (w908345 c U) → η.v892529 (v617641.v749107 p (some v₀)) = w085783 S n (w908345 c U) Z v₀
  dg : w518834 p (w908345 c U) → η.v201174 ≤ w852782 p n (w908345 c U)
  w459321 : w518834 p (w908345 c U) → ∀ x : ℝ≥0, x ≤ 1 →
    x * w183652 p n (v993865 r n (w868153 U)) (w908345 c U) ≤ w628217.v748064 OnePoint.infty (x • w541456 S n (v993865 r n (w868153 U)) Z) η
  w171322 : w518834 p (w908345 c U) → ∀ y, w228431 n y → w518834 p (w908345 y U) → w118923 p (w868153 U) (w908345 y U) →
    w183652 p n (w908345 y U) (w908345 c U) ≤ w628217.v748064 OnePoint.infty (w541456 S n (w908345 y U) Z) η
  gen : w518834 p (w908345 c U) → ∀ y, w228431 n y → w518834 p (w908345 y U) → ∀ v : v617641,
    w530770 (w628217.w220534 _ (w497057 S n (w908345 y U) Z v)) η = w362081 p n (w908345 y U) (w908345 c U)
  w899386 : w948984 p (w908345 c U) → ∀ v : v617641, η.v892529 (v617641.v749107 p v) = w497057 S n (w908345 c U) Z v
  w404222 : w948984 p (w908345 c U) → ∀ (v : ℤ) y, w228431 n y → w118923 p (w868153 U) (w908345 y U) →
    w183652 p n (w908345 y U) (w908345 c U) ≤ w628217.v748064 (v617641.v749107 p (some v)) (w085783 S n (w908345 y U) Z v) η

end w920300.w047857
