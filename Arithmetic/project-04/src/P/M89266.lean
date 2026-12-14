module

public import P.M28492
public import P.M83922
public import P.M01257
import P.M96181

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : w322504.{0} K}

theorem w366606.w924053 (S : w366606 M) {m : ℕ} (hS : S.tow067741.w083006 m) {k : ℕ} (D D' : v999155 M k) (b : Fin k → K)
    (l : Fin k → OnePoint K) (n : Fin k → ℕ) (hg : ∀ v, D.g v = w004295 (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.v240138 ((D.z v).step a)) (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.w132972 (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (w113067 : ∀ f' g', IsCoprime f' g' → w057002 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      w057002 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.v565840.v892529 (s, 1) = ((w057002 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.w132972 (w689577 f g s) ⊞₂ D.v565840.v892529 (s, 1) := by
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) := fun _ _ _ _ h =>
    w755553.w456485 hg (OnePoint.coe_injective h)
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := w097415 n Finset.univ (fun v => (b v : OnePoint K)) l hb
  have split := @w755553.w175651 _ _ _ _ _ _ S hS D D' b l n hg hg' hy hz G x y x' y' hG h h' hd
  have w938749 := w567745 hb hG h h' hd hfg
  by_cases w484628 : f * y = g * x
  · rw [w938749.1 w484628, split hfg w484628 s]
    congr 3
  ·
    obtain ⟨f', g', hc, w216849⟩ := w755553.v074849 (x := x) (y := y) <| by
      by_contra! h₀
      rw [h₀.1, h₀.2, w755553.w057505, zero_mul, zero_mul, sub_zero] at hd
      exact mul_ne_zero (w755553.w435104 b n) (w755553.w435104 b n) hd.symm
    have w814347 := w113067 f' g' hc
    rw [(w567745 hb hG h h' hd hc).1 w216849] at w814347
    have low := w938749.2 w484628
    obtain rfl : G = 0 := by omega
    rw [split hc w216849 s, Int.toNat_eq_zero.2 (by omega)]
    simp
end w357961.w080701
