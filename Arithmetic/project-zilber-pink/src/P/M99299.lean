module
public import P.M26028
import P.M90125
import P.M36741
import P.M46227

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ}

theorem w177853 (D : v999155 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.w932892 (w110438 g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : w569116 M) :
    D.v565840.w545985 c / ξ ≤ c.v748064 g (ξ⁻¹ • D.v565840.v892529 (w110438 g)) :=
  v522024.w177853 (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) c
theorem w130284 (hM : M.v296260 = 1) (D : v999155 M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.w932892 (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : w327685 z' R') : let x := (D.v892529 (-g 0 1, g 0 0)).w219048
    w225675 x ^ 2 / ξ - dist z'.w219048 (ξ⁻¹ • x) * w225675 x ≤
      (D.h hM).w625229 g z' R' - z'.v463997 * ∑ v, (D.z v).v463997 := by
  intro x
  have w423081 : D.v565840.v892529 (w110438 g) = D.v892529 (-g 0 1, g 0 0) := D.w775319 hoff
  have w850081 : (D.v565840.v892529 (w110438 g)).v463997 = ∑ v, (D.z v).v463997 := D.w818702 hoff.1
  have key := v522024.w798403 (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) hM z'
  rw [w569116.w588048 hg _ hz, w850081, w423081] at key
  change _ ≤ D.v565840.w625229 g z' R' - _
  linarith
theorem w248917 (Λ : w143928 K) (D D' : v999155 M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.v565840.v892529 p = (Λ.q : ℝ≥0) • D.v565840.v892529 (Λ.φ p.1, Λ.φ p.2) := by
  simpa only [Λ.w514851] using
    v522024.w929393 (v522024.w625649 Λ) D D' (fun v a => (hg v a).trans (Λ.w514851 _)) hz hp
theorem v254319 (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : v999155 M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.v565840.v892529 p = ((P : ℝ≥0) ^ i) • D.v565840.v892529 (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  rw [v522024.w929393 (v522024.w139327 (K := K) P i) D D' hg
    (fun v => by rw [hz v]; push_cast; rfl) hp]
  push_cast
  rfl
end w904492
end w357961
