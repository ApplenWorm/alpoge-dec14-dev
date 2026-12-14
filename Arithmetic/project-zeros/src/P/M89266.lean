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

theorem w366606.w924053 (S : w366606 M) {m : ℕ} (hS : S.tow067741.w083006 m) {k : ℕ} (D D' : v999155 M k)
    (b : Fin k → K) (l : Fin k → OnePoint K) (n : Fin k → ℕ)
    (hg : ∀ v, D.g v = w004295 (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.v240138 ((D.z v).step a))
    (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.w132972 (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (w113067 : ∀ f' g', IsCoprime f' g' →
      w057002 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      w057002 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.v565840.v892529 (s, 1) =
      ((w057002 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.w132972 (w689577 f g s) ⊞₂ D.v565840.v892529 (s, 1) := by
  classical
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) :=
    (OnePoint.coe_injective.comp (w755553.w456485 hg)).injOn
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := w097415 n Finset.univ _ l hb
  have key {f g} := w567745 (f := f) (g := g) hb hG h h' hd
  have fib {f g} := w755553.w175651 (f := f) (f' := g) hS hg hg' hy hz hG h h' hd
  by_cases w484628 : f * y = g * x
  · rw [(key hfg).1 w484628, fib hfg w484628 s]
    norm_cast
  obtain ⟨f₀, g₀, h₀, e₀⟩ : ∃ f₀ g₀ : K[X], IsCoprime f₀ g₀ ∧ f₀ * y = g₀ * x := by
    by_cases h0 : gcd x y = 0
    · exact ⟨1, 0, isCoprime_one_left, by simp [(gcd_eq_zero_iff _ _).1 h0]⟩
    refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero h0, ?_⟩
    rw [mul_comm, ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y), mul_comm,
      EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]
  have := (key h₀).1 e₀; have := w113067 f₀ g₀ h₀; have h2 := (key hfg).2 w484628
  obtain rfl : G = 0 := by omega
  rw [fib h₀ e₀ s, Int.toNat_eq_zero.2 (h2.trans (by simp))]
  simp [w903466.zero_smul']

end w357961.w080701
